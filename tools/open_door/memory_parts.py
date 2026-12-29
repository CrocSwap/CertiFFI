# SPDX-License-Identifier: Apache-2.0
"""The bytes of a load or a store that does not match a single field or element."""
from dataclasses import dataclass

from .memory import name


@dataclass(frozen=True)
class Piece:
    index: int
    field: str
    width: int
    start: int       # first byte in the field
    length: int


def field_parts(fields, offset, size, registers):
    """For each register, the pieces in increasing address order. Fields are sorted and disjoint."""
    result = []
    for reg in range(registers):
        at = offset + reg * size
        end = at + size
        pieces = []
        for i, (field, width, base) in enumerate(fields):
            if at >= base + width:
                continue
            if at < base:
                break
            n = min(end, base + width) - at
            pieces.append(Piece(i, field, width, at - base, n))
            at += n
            if at == end:
                break
        if at != end:
            raise ValueError(f"byte {at} is outside the named fields")
        result.append(pieces)
    return result


def joined(values):
    (value, low), *rest = values
    for high, size in rest:
        value = f"(@BitVec.append {8*size} {8*low} {high} {value})"
        low += size
    return value


def fields_value(parts, get):
    return joined((get(p.field) if p.width == p.length else
                  f"(BitVec.extractLsb' {8*p.start} {8*p.length} {get(p.field)})", p.length) for p in parts)


def elements_value(xs, start, count, width):
    return joined((f"({xs}.getD ({start} + {j}) 0)", width) for j in range(count))


def stored(parts, get, value):
    """The new fields, given the old ones and the value in one register."""
    offset = 0
    for part in parts:
        if part.width == part.length:
            new = f"(BitVec.extractLsb' {8*offset} {8*part.width} {value})"
        else:
            # A naturally aligned store inside a larger field is contained in that field.
            new = f"(replaceBytes {part.width} {get(part.field)} {part.start} {part.length} {value})"
        yield part.field, new
        offset += part.length


JOIN = """/-- The earlier field supplies the low bits of the joined load. -/
private theorem joinBytes {V : Bytes} {p : BitVec 64} {n m : Nat}
    {x : BitVec (n*8)} {y : BitVec (m*8)}
    (l : Versions.wordView V p n x)
    {q : BitVec 64} (r : Versions.wordView V q m y) (addr : q = p + BitVec.ofNat 64 n) :
    Versions.wordView V p (n+m) ((BitVec.append y x).cast (by omega)) := by
  subst q\n  apply (Versions.View.append l r).map_eq
  intro i hi
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases lt : i < n
  · simp only [ite_eq_left lt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
      BitVec.append_eq, BitVec.getLsbD_append, ite_eq_left (show 8 * i + k < n*8 by omega)]
  · simp only [ite_eq_right lt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
      BitVec.append_eq, BitVec.getLsbD_append, ite_eq_right (show ¬ 8 * i + k < n*8 by omega),
      show 8 * i + k - n * 8 = 8 * (i - n) + k by omega]"""

REPLACE = """/-- Replace `n` bytes starting at byte `k`. -/
def replaceBytes (z : Nat) (x : BitVec (z*8)) (k n : Nat) (v : BitVec (n*8)) : BitVec (z*8) :=
  Versions.pack (fun j => if k ≤ j ∧ j < k + n then v.extractLsb' (8 * (j-k)) 8 else x.extractLsb' (8*j) 8) z

private theorem replacePart {o z k n : Nat} {v : BitVec (n*8)} {r : Ranges} {ps : List Part}
    {x : BitVec (z*8)} {xs ys : Contents ps} (fit : k + n ≤ z) (rest : Updated (o+k) n v ps xs ys) :
    Updated (o+k) n v (⟨o, z, 1, r⟩ :: ps) (#v[x], xs) (#v[replaceBytes z x k n v], ys) := by
  refine Updated.part (k := k) fit ?_ ?_ rest
  · intro j hj
    change (replaceBytes z x k n v).extractLsb' (8 * (k+j)) 8 = _
    rw [replaceBytes, Versions.pack_byte _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · intro j hj miss
    change (replaceBytes z x k n v).extractLsb' (8*j) 8 = x.extractLsb' (8*j) 8
    rw [replaceBytes, Versions.pack_byte _ hj, if_neg (by omega)]"""


def join_proof(writer, views, array=False):
    proof, *rest = views
    for high in rest:
        writer.part_rules["join"] = JOIN
        how = "rw [BitVec.add_assoc, ← BitVec.ofNat_add]"
        if array:
            how += "; simp only [Nat.mul_add, Nat.add_zero]"
        else:
            how += " <;> rfl"
        proof = f"(joinBytes {proof} {high} (by {how}))"
    return proof


def struct_rule(w, t, parts, offset, size, alignment, store):
    a, n = t.name, size * len(parts)
    rule = f"bytes_{a}_{offset}_{size}_{len(parts)}_{alignment}"
    key = ("store_" if store else "load_") + rule
    if key in w.part_rules:
        return rule
    k = w.at[a]
    obj = f"m.{a}"
    get = lambda f: f"{obj}.{name(f)}"
    head = (f"theorem {key} (call : Call E s m0) (now : {w.here()}) {{p : BitVec 64}}\n"
            f"    (at_ : p = {a}Block.base s + BitVec.ofNat 64 {offset})")
    span = f"SpanAt (InAreas (touched s m0)) p {n} {alignment}"
    if store:
        changes = ", ".join(f"{name(f)} := {v}" for f, v in stored(parts[0], get, "v"))
        updated = "trivial"
        for f, b, o in reversed(t.struct.fields):
            if o + b <= offset or offset + n <= o:
                step = "Updated.miss (by decide)"
            elif b <= n:
                step = "Updated.hit (by decide) (by decide) rfl"
            else:
                w.part_rules["replace"] = REPLACE
                step = f"replacePart (k := {offset-o}) (by decide)"
            updated = f"({step} {updated})"
        post = w.here(mem=w.update(t, changes), v=f"(patch V p {n} (fun j => d.extractLsb' (8 * j) 8))")
        w.part_rules[key] = f"""{head}
    {{d v : BitVec ({n} * 8)}} (data : d = v) : {span} ∧ WriteNormalOK E s p {n} ∧
      {post} := by
  exact now.storeField (y' := {w.cells(t)} {{ {obj} with {changes} }}) call.{a}_given rfl (i := {k}) rfl at_ data
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) {updated}"""
    else:
        use = ".inr" if t.writes else ".inl"
        value = joined((fields_value(lane, get), size) for lane in parts)
        views, steps = [], []
        for lane in parts:
            for p in lane:
                view = f"(q{'.2'*p.index}.1 0 (by decide))"
                if p.width != p.length:
                    view = f"({view}.lane {p.start} {p.length} (by decide))"
                    steps += [f"  have part{len(views)} := {view}", f"  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at part{len(views)}"]
                    view = f"part{len(views)}"
                views.append(view)
        proof = join_proof(w, views)
        w.part_rules[key] = f"""{head} :
    {span} ∧ ReadOK s V p {n} {value} := by
  refine now.loadField call.{a}_given ({use} rfl) (List.mem_of_getElem? (i := {k}) rfl) at_
    (by decide) (by decide) (by decide) ?_
  intro q\n{chr(10).join(steps)}\n  exact {proof}"""
    return rule


def array_rule(w, t, size, registers):
    a, z, n = t.name, t.size, size * registers
    count = n // z
    rule = f"bytes_{a}_{size}_{registers}"
    key = "load_" + rule
    if key in w.part_rules:
        return rule
    use = ".inr" if t.writes else ".inl"
    value = elements_value(f"m.{a}", "i", count, z)
    steps = []
    for j in range(count):
        steps.append(f"  have h{j} := h.element (i := i + {j}) (by omega)")
    proof = join_proof(w, (f"h{j}" for j in range(count)), array=True)
    w.part_rules[key] = f"""theorem {key} (call : Call E s m0) (now : {w.here()}) {{p : BitVec 64}} {{i : Nat}}
    (at_ : p = itemAt s {a}Array i) (hi : i + {count-1} < m.{a}.length) :
    SpanAt (InAreas (touched s m0)) p {n} 1 ∧ ReadOK s V p {n} {value} := by
  subst p
  have mem := List.mem_of_getElem? (show (objects s m0 m)[{w.at[a]}]? =
    some (arrayObj s {a}Array m0.{a}.length m.{a}) from rfl)
  have h : ArrayHolds s {a}Array V m0.{a}.length m.{a} := now.holds _ mem
  have hx : i + {count} ≤ m0.{a}.length := h.length ▸ hi
  have span := item_span call.{a}_given (now.mem mem) (i := i) (k := {count}) hx
  refine ⟨⟨span.low, Nat.mod_one _, span.covers⟩, ((call.{a}_given.read ({use} rfl)).1.sub _ _ (items_fit (size := {z}) (i := i) (k := {count}) hx)).readOK ?_⟩
{chr(10).join(steps)}
  exact {proof}"""
    return rule
