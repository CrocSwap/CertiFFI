# SPDX-License-Identifier: Apache-2.0
"""NOT FULLY REVIEWED, see NOTE in write_run.py. One call for `Satisfiable`, and one in which the model changes the struct.

`choose` runs the few instructions in Python to find contents for which stores run and something changes. It is only a search:
Lean proves that the call meets the premises, and that the model changes a field in it.
"""
import random
import re

from . import leaf_run as run_arm
from .leaf_run import Unknown

START = 1 << 32     # `Ordinary` in Works.lean asks for data at 2^32 or above.
STOP = 0x3000


LARGEST = 1024      # bytes: 1024 passed in 68 s; 4096 ended after 6 minutes for lack of memory


def pages(size):
    """The numbers of all 4096-byte pages that the example struct touches: each must be mapped for writing."""
    return list(range(START // 4096, (START + max(size, 1) - 1) // 4096 + 1))


def _bytes(struct, values):
    data = bytearray(b"\xEE" * struct.size)     # padding
    for f, x in zip(struct.fields, values, strict=True):
        for e in range(f.count):
            data[f.offset + f.size * e:f.offset + f.size * (e + 1)] = (x + e).to_bytes(f.size, "little")
    return bytes(data)


COUNT = 3           # elements of the array
BYTES = (0xAA, 0xBB, 0xCC)


def allowed(tree, fields, numbers):
    """`requires` for one call. `fields` and `numbers`: values by name."""
    if tree[0] == "true":
        return True
    if tree[0] == "and":
        return allowed(tree[1], fields, numbers) and allowed(tree[2], fields, numbers)
    a, b = ({"field": lambda x: fields[x[2]], "number": lambda x: numbers[x[1]], "const": lambda x: x[1]}[x[0]](x) for x in tree[1:])
    return a < b if tree[0] == "lt" else a <= b


def _constants(rows, tree):
    """Numbers that the code or `requires` compares with, and their neighbours."""
    found = {int(x) for x in re.findall(r"'const', (\d+)", str(tree))}
    for row in rows:
        w = row.word
        if w >> 24 & 0x1F == 0x11:
            found.add((w >> 10 & 0xFFF) << 12 * (w >> 22 & 1))
        elif w >> 23 & 0x3F == 0x25:
            found.add((w >> 5 & 0xFFFF) << 16 * (w >> 21 & 3))
        elif w >> 25 & 0x3F == 0x1B:
            found.add(1 << ((w >> 31) << 5 | w >> 19 & 31))
        elif w >> 21 & 0x3FF == 0x3D2 and w >> 11 & 1:
            found.add(w >> 16 & 31)
    return sorted({y for x in found for y in (x - 1, x, x + 1) if y >= 0})


def choose(rows, h):
    """A call: contents of the fields, the numbers by register, and which areas a store changes there. Lean proves whatever this finds."""
    struct, array, words = h.struct, h.array, [row.word for row in rows]
    pool, draw = _constants(rows, h.requires), random.Random(1)
    cells = [*struct.fields, *h.numbers]

    def value(k, x, first):
        if array and k == array.start:
            return START + struct.size
        if array and k == array.length:
            return COUNT
        bits = x.bits if k >= len(struct.fields) else 8 * x.size
        top = 1 << (bits - 1)
        plain = (0x7F - k, 1 + k, 0, top + 2 + k, 4 + k)       # on both sides of the sign bit
        return (plain[0] if first else draw.choice(plain if not pool or draw.random() < 0.5 else pool)) % (1 << bits)
    best, score, areas, why = None, None, (False, False), set()
    for turn in range(3000):
        values = [value(k, x, turn == 0) for k, x in enumerate(cells)]
        fields, numbers = values[:len(struct.fields)], {n.reg: v for n, v in zip(h.numbers, values[len(struct.fields):])}
        if not allowed(h.requires, {f.name: v for f, v in zip(struct.fields, fields) if f.count == 1}, {n.name: numbers[n.reg] for n in h.numbers}):
            continue
        before = _bytes(struct, fields) + (bytes(BYTES) if array else b"")
        try:
            after, stores, _ = run_arm.run(words, {h.reg: START} | numbers, START, before)
        except Unknown as reason:
            why.add(str(reason))
            if str(reason) == "outside":
                continue        # `requires` must exclude such a call: Lean finds the store that is not permitted.
            if best is None:
                best = fields, numbers
            continue
        cut = struct.size
        here = after[:cut] != before[:cut], after[cut:] != before[cut:]
        new = sum(here), stores, sum(x != y for x, y in zip(before, after))
        if score is None or new > score:
            best, score, areas = (fields, numbers), new, here
    if best is None:
        raise ValueError("no call was found in which " + ("`requires` holds and " if h.requires != ("true",) else "") + "the function stays inside "
                         "the struct and the array. " + ("The function writes or reads outside in every call that was tried" if why else
                                                         "Perhaps no call meets `requires`"))
    return (*best, areas)


def emit(fn, h, contents):
    t = h.struct
    if t.size > LARGEST:
        raise ValueError(f"{t.name} has {t.size} bytes. This version supports a written struct of at most {LARGEST} bytes. The function may be right: "
                         "the proof checks each byte of the struct in an example call, and for a larger one Lean needs too much memory")
    values, given, moved = choose(fn.rows, h)
    data = _bytes(t, values) + (bytes(BYTES) if h.array else b"")
    total = len(data)
    words = ", ".join(f"{w:#010x}" for w in fn.words)
    end, sites = fn.pc + 4 * len(fn.words), ", ".join(str(fn.pc + 4 * i) for i in range(len(fn.words)))

    def shape(f, x):
        texts = [f"{x + e:#x}#{8 * f.size}" for e in range(f.count)]
        return texts[0] if f.count == 1 else "#v[" + ", ".join(texts) + "]"
    shown = [shape(f, x) for f, x in zip(t.fields, values, strict=True)]
    if any(f.count > 1 for f in t.fields):
        raise ValueError(f"{t.name} has an array as a field. This is not supported yet in a struct that is written. If the array is short, you can "
                         "declare each element as a field of its own")
    holds = "\n".join(f"""theorem holds{k} : Versions.wordView (memory start) (struct0.base start + BitVec.ofNat 64 {f.offset}) {f.size} {shown[k]} := by
  rw [pointer0, ← BitVec.ofNat_add]
  exact (view (a := {START + f.offset}) (n := {f.size}) (x := {shown[k]}) (inside (by decide) (by decide)) (by decide +kernel)).bytes"""
                      for k, f in enumerate(t.fields))
    held = "trivial"
    for k in reversed(range(len(t.fields))):
        held = f"(Holds.field holds{k} {held})"
    whole = f"{int.from_bytes(data[:t.size], 'little'):#x}#({t.size} * 8)"
    differ = " ∨ ".join(f"{t.lean}.{f.name} y ≠ {t.lean}.{f.name} x" for f in t.fields)
    def some(x):
        return f"(some {x})" if h.null else x
    arr, parts = h.array is not None, h.parts
    rows_, given_rows = ("[array0]", "(bytes3, ())") if arr else ("[]", "()")
    registers = "(Vector.replicate 31 (0 : BitVec 64))"
    for r, x in [(h.reg, START), *((n.reg, given[n.reg]) for n in h.numbers)]:
        registers = f"({registers}.setIfInBounds {r} {x:#x})"
    registers += ".setIfInBounds 30 stopPC"
    args = ("Example.loadedHere Example.safe (Platform.Linked.det Example.checked) Example.entered Example.stopLow Example.link\n"
            "    Example.given0 Example.stackPointer Example.high" + (" Example.given1 Example.apart Example.high1 (by decide) (by decide)" if arr else ""))
    numbers = "\n".join(f"""theorem number{n.reg} : arg {n.bits} start {n.reg} = {given[n.reg]:#x}#{n.bits} := by
  unfold arg
  rw [registers]
  decide +kernel""" for n in h.numbers)
    known = ", ".join(f"Example.number{n.reg}" for n in h.numbers)
    call = f"(_root_.{h.model} " + h.call(some("Example.fields"), "Example.bytes3", lambda n: f"(arg {n.bits} Example.start {n.reg})") + ")"
    needs = "needs " + h.call("Example.fields", "Example.bytes3", lambda n: f"(arg {n.bits} Example.start {n.reg})")

    def decided(prop):
        return f"(by\n    show {prop}\n" + ("    unfold needs\n" if prop.startswith("needs ") else "") + (f"    try rw [{known}]\n" if known else "") + "    decide +kernel)"
    allow_here = decided(needs) if h.requires != ("true",) else "trivial"

    def changes(name, there, inside, proof):
        if not there:
            return f"""
-- No call was found in which the function changes `{name}`. The message must say so."""
        return f"""
/-- A covered call in which your model changes `{name}`. Without this theorem the message must warn. -/
theorem changes_{name} : Satisfiable code [] [struct0] {rows_} [] [] (fun s xs ys => allowed s xs ys ∧ {inside}) (fun _ _ _ => 0) 0 :=
  satisfiable_of (x := Example.fields){' (ys := Example.bytes3)' if arr else ''} ⟨{allow_here}, {proof}⟩ {args}"""
    outs = "(value s xs ys)"
    if h.null:
        gives, old = parts(call)["struct"], "Example.fields"
        back = f"({gives}.getD {old})"
        inside = (f"∃ x y : Contents parts0, (xs.1 : Option (Contents parts0)) = some x ∧ ({outs}.2.1.1 : Option (Contents parts0)) = some y ∧ "
                  "Changes x y")
        changed = changes(h.name, moved[0], inside, f"⟨{old}, {back}, rfl, (some_of {decided(gives + '.isSome = true')} rfl).symm, "
                          f"{decided(f'Changes {old} {back}')}⟩")
    else:
        changed = changes(h.name, moved[0], f"Changes xs.1 {outs}.2.1.1", decided(f"Changes Example.fields {parts(call)['struct']}"))
    if arr:
        changed += changes(h.array.name, moved[1], f"{outs}.2.2.1 ≠ ys.1", decided(f"{parts(call)['array']} ≠ Example.bytes3"))
    views = list_part(h, fn) if arr else ""
    signature = ("(ys, ())", " {ys : List (BitVec 8)}", f"""
    (given1 : ArrayGiven array0 E s ys) (sep : Versions.Apart (struct0.base s) {t.size} (array0.place.address s) (1 * ys.length))
    (high1 : 2^32 ≤ (array0.place.address s).toNat) (two : 2 ≤ ys.length) (few : ys.length < 2^20)""") if arr else ("()", "", "")
    if arr:
        ending = f"""  have both : ∀ a ∈ data, a ∈ [(⟨true, struct0.base s, {t.size}⟩ : Area), ⟨true, array0.place.address s, 1 * ys.length⟩] := fun a mem => mem
  refine ⟨loaded, safe, det, at0, low, link, (fun _ h => nomatch h), ⟨given, trivial⟩, ⟨given1, trivial⟩, allow, ?_,
    fun h => absurd rfl h, rfl, ?_, apart_all _ sep, apart_all _ sep, ?_, ?_, fun _ => two, trivial⟩
  · rw [sp]; decide
  · intro a mem
    have one := both a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · show 0 < {t.size}
      decide
    · show 0 < 1 * ys.length
      omega
  · intro a mem
    have one := both a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact high
    · exact high1
  · show {t.size} + (1 * ys.length + 0) < 2^32
    omega"""
    else:
        ending = f"""  refine ⟨loaded, safe, det, at0, low, link, (fun _ h => nomatch h), ⟨given, trivial⟩, trivial, allow, ?_,
    fun h => absurd rfl h, rfl, ?_, ?_, ?_, ?_⟩
  · rw [sp]; decide
  · intro a mem
    have one : a ∈ [(⟨true, struct0.base s, {t.size}⟩ : Area)] := mem
    obtain rfl := List.mem_singleton.mp one
    show 0 < {t.size}
    decide
  · intro i j hi hj lt
    have two : j < 2 := hj
    obtain rfl : i = 0 := by omega
    exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
  · intro i j hi hj lt
    have two : j < 2 := hj
    obtain rfl : i = 0 := by omega
    exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
  · refine ⟨fun a mem => ?_, (by show {t.size} + 0 < 2^32; decide), trivial⟩
    have one : a ∈ [(⟨true, struct0.base s, {t.size}⟩ : Area)] := mem
    obtain rfl := List.mem_singleton.mp one
    exact high"""
    return f"""/-! ## One call that the claim covers. All its data lies at 2^32 = {START}. -/
namespace Example
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
/-- All data as ONE number, so that the kernel finds a byte with one shift. A list of words was too slow for large structs. -/
def stored : BitVec ({total} * 8) := {int.from_bytes(data, 'little'):#x}#({total} * 8)
def page (i : Nat) : BitVec 8 :=
  if {fn.pc} ≤ i ∧ i < {end} then wordByte [{words}] (i - {fn.pc}) else
  if {START} ≤ i ∧ i < {START + total} then stored.extractLsb' (8 * (i - {START})) 8 else 0
def sites : List Nat := [{sites}]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites {START} {pages(total)}
abbrev stopPC : BitVec 64 := {STOP:#x}#64
abbrev args : SynCore.Input := ⟨page, {registers}, 0x2000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping {fn.pc}#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC {START} {total}
def accessPlan : AccessPlan := Layout.plan (fun _ => code.pc) (fun _ => code.width) [code.text]
def fields : Contents parts0 := {contents(t, shown)}
theorem mapped : (Platform.Linked.valid mapping page sites stopPC && mapping.outputOK {START} {total}) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK {START} {total} = true := (Bool.and_eq_true_iff.mp mapped).2
theorem inside {{a n : Nat}} (low : {START} ≤ a) (high : a + n ≤ {START} + {total}) : mapping.rangeOK a n = true :=
  range_part (range_of_output window) low high
theorem loadedHere : Loaded code.pc accessPlan machine :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => code.width) (ts := [code.text]) (t := code.text) (by decide +kernel)
    (List.Mem.head _)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := code.text.words)
      (count := code.text.count) (ret := stopPC) (by decide +kernel)) rows
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ {START} ∨ {START} + {total} ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem entered : At machine (site code.pc 0) start := by
  have entry : site code.pc 0 = BitVec.ofNat 64 {fn.pc} := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := {fn.pc}) rfl checked (by decide +kernel)
theorem pointer0 : struct0.base start = BitVec.ofNat 64 {START} := rfl
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = {registers} := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 8192#64 := rfl
theorem high : 2^32 ≤ (struct0.base start).toNat := by rw [pointer0]; decide
theorem view {{a n : Nat}} {{x : BitVec (n * 8)}} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping {fn.pc}#64 a n x rfl ok eq
theorem readWhole : ReadOK start (memory start) (BitVec.ofNat 64 {START}) {t.size} ({whole}) := view (inside (by decide) (by decide)) (by decide +kernel)
theorem readable : Access.ReadGrant start (BitVec.ofNat 64 {START}) {t.size} :=
  ⟨⟨readWhole.low, readWhole.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readWhole.bytes j hj⟩⟩
theorem writable : Access.WriteGrant machine start (BitVec.ofNat 64 {START}) {t.size} := by
  refine ⟨⟨readWhole.low, readWhole.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) {fn.pc}#64 window
      ({START} + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) {fn.pc}#64 window
      {START} {t.size} (by decide) (by decide)).inW
{numbers}
{holds}
theorem given0 : BlockGiven struct0 machine start fields := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, {held}, valid_free _ (by decide) _⟩, fun _ => ?_⟩
  · rw [pointer0]; decide
  · rw [pointer0]; decide
  · rw [pointer0]; decide
  · rw [pointer0]; exact readable
  · rw [pointer0]; exact writable{views}
end Example

theorem satisfiable_of {{P : State → Ins [struct0] → Rows {rows_} → Prop}} {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{x : Contents parts0}}{signature[1]}
    (allow : P s ({some("x")}, ()) {signature[0]}) (loaded : Loaded code.pc plan E) (safe : E.Safe) (det : CodeDet E.code)
    (at0 : At E (site code.pc 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (given : BlockGiven struct0 E s x)
    (sp : s.regs.SP_EL0 = 8192#64) (high : 2^32 ≤ (struct0.base s).toNat){signature[2]} :
    Satisfiable code [] [struct0] {rows_} [] [] P (fun _ _ _ => 0) 0 := by
  refine ⟨plan, E, s, ({some("x")}, ()), {signature[0]}, ?_⟩
  intro n data
{ending}
theorem satisfiable : Satisfiable code [] [struct0] {rows_} [] [] allowed (fun _ _ _ => 0) 0 :=
  satisfiable_of (x := Example.fields){' (ys := Example.bytes3)' if arr else ''} {allow_here} {args}
/-- At least one field is another number. -/
abbrev Changes (x y : Contents parts0) : Prop := {differ}{changed}"""


def list_part(h, fn):
    """The array of the example: it lies directly behind the struct."""
    a, t = START + h.struct.size, h.struct
    f, g = h.array.start, h.array.length
    size = t.fields[g].size
    cases = " | ".join(["rfl"] * COUNT)
    which = " ∨ ".join(f"i = {i}" for i in range(COUNT))
    bytes_ = "\n".join(f"""theorem byte{i} : Versions.wordView (memory start) (array0.place.address start + BitVec.ofNat 64 (1 * {i})) 1 {x:#x}#8 := by
  rw [pointer1, ← BitVec.ofNat_add]
  exact (view (a := {a + i}) (n := 1) (x := {x:#x}#8) (inside (by decide) (by decide)) (by decide +kernel)).bytes""" for i, x in enumerate(BYTES))
    where = f"(number (memory %s) (struct0.place.address %s + BitVec.ofNat 64 {t.fields[g].offset}) {size}).toNat"
    count = lambda s: f"(if struct0.place.address {s} = 0 then 0 else {where % (s, s)})"
    return f"""
/-- The array begins where the field `{t.fields[f].name}` points. -/
abbrev bytes3 : List (BitVec 8) := [{', '.join(f'{x:#x}' for x in BYTES)}]
theorem pointer1 : array0.place.address start = BitVec.ofNat 64 {a} := (given0.pointer holds{f}).trans (by decide)
theorem readBytes : ReadOK start (memory start) (BitVec.ofNat 64 {a}) {COUNT} ({int.from_bytes(bytes(BYTES), 'little'):#x}#({COUNT} * 8)) :=
  view (inside (by decide) (by decide)) (by decide +kernel)
theorem readableBytes : Access.ReadGrant start (BitVec.ofNat 64 {a}) {COUNT} :=
  ⟨⟨readBytes.low, readBytes.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readBytes.bytes j hj⟩⟩
theorem writableBytes : Access.WriteGrant machine start (BitVec.ofNat 64 {a}) {COUNT} := by
  refine ⟨⟨readBytes.low, readBytes.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) {fn.pc}#64 window
      ({a} + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) {fn.pc}#64 window
      {a} {COUNT} (by decide) (by decide)).inW
{bytes_}
theorem words3 : StoreLoop.Words (memory start) (array0.place.address start) 1 bytes3 := by
  intro i hi
  have small : i < {COUNT} := hi
  obtain {cases} : {which} := by omega
{chr(10).join(f'  · exact byte{i}' for i in range(COUNT))}
theorem count3 : {count('start')} = {COUNT} :=
  (ite_eq_right (show ¬ struct0.place.address start = 0 from given0.some)).trans
    ((congrArg BitVec.toNat (number_of_view holds{g})).trans (by decide))
/-- For ANY state: with the example state in it, `show` would unfold that whole state. -/
theorem given_of {{E : Env}} {{s : State}} {{ys : List (BitVec 8)}} (count : {count('s')} = ys.length)
    (low : (array0.place.address s).toNat + 1 * ys.length ≤ 2^55) (read : Access.ReadGrant s (array0.place.address s) (1 * ys.length))
    (words : StoreLoop.Words (memory s) (array0.place.address s) 1 ys) (write : Access.WriteGrant E s (array0.place.address s) (1 * ys.length)) :
    ArrayGiven array0 E s ys := ⟨count, low, Nat.mod_one _, fun _ => ⟨read, words⟩, fun _ => write⟩
theorem given1 : ArrayGiven array0 machine start bytes3 :=
  given_of count3 (by rw [pointer1]; decide) (by rw [pointer1]; exact readableBytes) words3 (by rw [pointer1]; exact writableBytes)
theorem apart : Versions.Apart (struct0.base start) {t.size} (array0.place.address start) (1 * bytes3.length) := by
  rw [pointer0, pointer1]
  intro i hi
  have small : i < {COUNT} := hi
  obtain {cases} : {which} := by omega
  all_goals decide
theorem high1 : 2^32 ≤ (array0.place.address start).toNat := by rw [pointer1]; decide"""
