# SPDX-License-Identifier: Apache-2.0
"""One call that meets every condition of the claim of memory.py, and with it the whole record `Certified`.

The structs and arrays lie one behind the other from 2^32 on, each pointer leads to its area, a length is 3, a position is 1.
Lean proves that this call meets the conditions, so nothing here is trusted. `--value l.cap=5` sets another number.
"""
from tools.open_door import long_code

START = 1 << 32
STOP = 0x3000
SP = 0x2000
EXAMPLE_BASE = 0x10000000


def numbers(w, given, start_addr=START):
    """The addresses, the fields, the elements and the argument registers of the call."""
    from tools.open_door.memory import stop
    m, at, here, count = w.m, {}, start_addr, {}
    for t in w.all:
        if t.of and f"{t.of[0]}.{t.of[1]}" in given:
            stop(f"--value {t.of[0]}.{t.of[1]}: this field holds the address of {t.name}; the example sets this address itself")
    values, regs = {}, {}
    for t in m.structs:
        for k, (f, b, _) in enumerate(t.struct.fields):
            values[t.name, f] = given.pop(f"{t.name}.{f}", k + 1)
    for i, (n, b, r) in enumerate(m.numbers):
        regs[r] = given.pop(n, i + 5)
    for t in m.arrays:
        if len(t.length) == 1:
            count[t.name] = t.length[0]
        elif t.length[0] == "until":
            _, nm, r = t.length
            if r is not None:
                regs[r] = w.asked.get(nm, 4)        # by itself the zero comes before the limit
                if not 2 <= regs[r] < 1 << 64:
                    stop(f"--example needs a U64 limit of at least 2 for {t.name}: the ordinary call needs two elements")
            count[t.name] = 3 if r is None else min(3, regs[r])
        elif t.length[0] == "end":
            count[t.name] = given.pop(f"{t.name}.length", 3)
        elif t.length[0] == "x":
            _, r, nm, k, b, signed = t.length
            val = w.asked.get(nm, 3)
            regs[r] = val
            raw = val % (1 << b)
            count[t.name] = k * (0 if signed and raw >= (1 << (b - 1)) else raw)
        else:
            k, s, f, signed = t.length
            if f"{s}.{f}" not in w.asked:
                values[s, f] = 3
            b = next(sz for y, sz, _ in w.thing(s).struct.fields if y == f)
            raw = values[s, f] % (1 << (8 * b))
            count[t.name] = k * (0 if signed and raw >= (1 << (8 * b - 1)) else raw)
    if given:
        stop(f"--value {sorted(given)[0]}: the memory line has no such number")
    for t in w.all:
        here = -(-here // 16) * 16
        at[t.name] = here
        here += t.struct.size if t.struct else t.size * count[t.name]
        if t.reg is not None:
            regs[t.reg] = at[t.name]
            if not t.struct and t.length[0] == "end":
                regs[t.length[1]] = here
        else:
            values[t.of] = at[t.name]
    for (s, f), a in m.position.items():
        k = w.asked.get(f"{s}.{f}", min(1, count[a]))
        values[s, f] = at[a] + w.thing(a).size * k
    items = {n: [(7 * i + 9) % 256 for i in range(c)] for n, c in count.items()}
    for t in m.arrays:
        if t.length[0] == "until" and (t.length[2] is None or regs[t.length[2]] > count[t.name]):
            items[t.name][-1] = 0
    return at, values, items, regs, here - start_addr


def fair(w, c):
    """What the author of an assumption owes beside the model. For the descriptions that `assumable` lets through it follows from their form."""
    other = w.assumes[c][2].m
    O = f"OpenDoor.{c}"
    nulls = "⟨" + ", ".join([(f"(by intro _; cases h : x{'.2' * i}.1 <;> simp [{c}_, OrNull.option, Back.option, {O}.value, {O}.back, {O}.view, {O}.model, h]; all_goals try (split <;> simp))" if t.writes and t.null else "(by intro h; first | rfl | exact nomatch h)") for i, t in enumerate(other.structs)] + ["trivial"]) + "⟩" if other.structs else "trivial"
    valid = "⟨" + ", ".join(["(by first | exact valid_free _ (by decide) _ | trivial | (split <;> first | exact valid_free _ (by decide) _ | trivial))"] * len(other.structs) + ["trivial"]) + "⟩" if other.structs else "trivial"
    used = sorted({(r, b) for _, b, r in other.numbers})
    same = "".join(f"\n    have a{r}_{b} : arg {b} s {r} = arg {b} t {r} := h.arg {r} {b} (by decide) (by decide) (by show _ ∈ {O}.inputs; simp [{O}.inputs])" for r, b in used)
    return f"""/-- The model of `{c}` keeps NULL and the permitted values, and looks only at the arguments that its description names. -/
theorem Example.{c}_fair : {c}_.Fair where
  nulls _ x _ := {nulls}
  valid _ _ _ := {valid}
  lengths _ _ _ := trivial
  named s t h := by{same}
    constructor <;> funext x y
    · show {O}.value {O}.model s x y = {O}.value {O}.model t x y
      simp only [{O}.value, {O}.view, {O}.back{''.join(f', a{r}_{b}' for r, b in used)}]
    · rfl"""


def assumed_end(w):
    """`result` for a function that calls assumed ones: the certificate, with what the author has proved, `works`."""
    m, N, names = w.m, w.m.stack, list(w.m.assumes)
    ret = f".bits {m.returns[1]} 0 {m.returns[0]}" if m.returns else ".void"
    claim = f"CertifiedWith {w.list} 0 [] code [] blocks arrays [] [] true 18 ({ret}) [] [] [] allowed (fun _ _ _ => {N}) {N} none (value model)"
    lines = [fair(w, c) for c in names]
    lines.append(f"""/-- **The certificate.** It holds what `works` says, the check of the header and of each assumption, and one ordinary call.
CONDITIONAL on what is assumed of {', '.join(f'`{c}`' for c in names)}: nobody has proved that. -/
theorem result : {claim} where
  sound := by decide +kernel
  placed := by unfold Placed; decide
  constantsSound := rfl
  assumedSound := by decide +kernel
  assumedFair := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a {'(' + ' | '.join(['rfl'] * len(names)) + ')'}
{chr(10).join(f'    · exact Example.{c}_fair' for c in names)}
  assumedOnce := by decide +kernel
  assumedUnknown := by unfold UnknownCode; decide +kernel
  assumedOutside := by decide +kernel
  assumedReturns := by decide +kernel
  assumedSites := .of (by decide +kernel)
  outsideCode := nofun
  dataAligned := rfl
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl {N}, rfl⟩
  named := fun _ _ h => ⟨(named model h).1, (named model h).2, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := Example.satisfiable
  works := works
/-- The certificate holds the ordinary call itself (`satisfiable`), so the example is the certificate. -/
theorem Example.runs : {claim} := result""")
    return "\n".join(lines)


def constants_end(w, model="model", reach=""):
    """`result` for a function that reads constants of the program file: the certificate, with what the author has proved, `works`."""
    m, N = w.m, w.m.stack
    ret = f".bits {m.returns[1]} 0 {m.returns[0]}" if m.returns else ".void"
    named = "[" + ", ".join(f"{t.name}_" for t in m.constants) + "]"
    claim = f"CertifiedWith [] 0#64 {named} code [{reach}] blocks arrays [] [] false 18 ({ret}) [] [] [] allowed (fun _ _ _ => {N}) {N} none (value {model})"
    return f"""/-- **The certificate.** It holds what `works` says, the check of the header and of the constants, and one ordinary call.
`check --constant` compares the bytes of the constants with the program file. -/
theorem result : {claim} where
  sound := by decide +kernel
  placed := ⟨rfl, by decide⟩
  constantsSound := by
    simp only [constantsSound, List.all_cons, List.all_nil, Platform.Linked.agreeSelf, Bool.true_and, Bool.and_true]
    decide +kernel
  assumedSound := rfl
  assumedFair := nofun
  assumedOnce := List.nodup_nil
  assumedUnknown := nofun
  assumedOutside := rfl
  assumedReturns := rfl
  assumedSites := nofun
  outsideCode := by unfold OutsideCode; decide +kernel
  aligned := by decide +kernel
  dataAligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl {N}, rfl⟩
  named := fun _ _ h => ⟨(named {model} h).1, (named {model} h).2, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := Example.satisfiable
  works := works
/-- The certificate holds the ordinary call itself (`satisfiable`), so the example is the certificate. -/
theorem Example.runs : {claim} := result"""



def table_locations(w):
    shift = EXAMPLE_BASE if w.m.anywhere else 0
    return {n: (shift + a, raw) for n, (a, raw) in w.bytes.items()}


def file_proof(w, fn, code, named):
    """Prove `FileData` with one page-table walk per page and a symbolic byte proof when constants do not overlap."""
    consts = w.m.constants
    if not consts:
        return ""
    code_spans = [(pc, pc + 4 * len(ws)) for pc, ws in code]
    locations = table_locations(w)
    byte_order = list(locations.items())
    spans = code_spans + [(at_, at_ + len(raw)) for _, (at_, raw) in byte_order]
    ordered = sorted(spans)
    disjoint = all(s1 <= s2 for (_, s1), (s2, _) in zip(ordered, ordered[1:])) and all(t.name in w.bytes for t in consts)
    if not disjoint and w.m.anywhere:
        from tools.open_door.memory import stop
        stop("--example: the code and a table overlap in the program file")
    if not disjoint:
        return f"""
/-- The bytes of the program file stand in this state. -/
theorem file_ : FileData start 0#64 {named} := Platform.Linked.fileData (d := args) mapping {fn.pc}#64 {named} rfl (by decide +kernel)"""
    pos = {n: len(code) + k for k, (n, _) in enumerate(byte_order)}
    branches = []
    for t in consts:
        at_, raw = w.bytes[t.name]
        negs = ", ".join(["ite_eq_right (by omega)"] * pos[t.name])
        step = f"{negs}, ite_eq_left (by omega)" if negs else "ite_eq_left (by omega)"
        branches.append(f"""  · have hlen : {t.name}_.bytes.length = {len(raw)} := by decide +kernel
    have hj' : j < {len(raw)} := hlen ▸ hj
    have hat : {t.name}_.at_ = {at_} := rfl
    rw [hat]
    change page ({locations[t.name][0]} + j) = _
    unfold page
    rw [{step}, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, Option.getD_some]""")
    split = " | ".join(["rfl"] * len(consts))
    base, pages = "0#64", f"fileDataPages (d := args) mapping {fn.pc}#64 {named} rfl (by decide +kernel)"
    if w.m.anywhere:
        base = f"{EXAMPLE_BASE:#x}#64"
        pages = (f"fileDataPages_at (d := args) mapping {EXAMPLE_BASE + fn.pc}#64 {base} {named} "
                 "rfl (by decide +kernel) (by decide) (by decide +kernel)")
    return f"""
/-- The bytes of the program file stand in this state. -/
theorem file_ : FileData start {base} {named} := by
  refine Platform.Linked.{pages} ?_
  intro c hc j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with {split}
""" + "\n".join(branches)


def write(w, fn, asked, model="model", others=()):
    """`others`: (name, image) of each function that this one calls."""
    if w.m.variables:
        from tools.open_door import memory_variables
        return memory_variables.write_example(w, fn, asked, model=model)
    from tools.open_door.memory import stop
    w.asked = dict(asked)
    signed, anywhere = w.m.signed, w.m.anywhere
    plat = "Pac.On" if signed else "Platform.Linked"
    shift = EXAMPLE_BASE if anywhere else 0
    entry_pc = shift + fn.pc
    low_code = min([entry_pc, *(shift + g.pc for _, g in others)])
    base_data = 0x5000 if (signed and not w.m.constants and low_code >= 1 << 20) else START
    at, values, items, regs, total = numbers(w, dict(asked), base_data)
    N, call = w.m.stack, bool(w.m.stack)
    assumes, kind = list(w.m.assumes), "SatisfiableVector code" if w.vector else "Satisfiable code"
    enabled = ["enabled", "enabled : Simd.Enabled s", "Simd.Enabled s → "] if w.vector else ["", "", ""]
    if assumes:
        kind = f"SatisfiableWith {w.list} 0 [] code"
    consts, extra = w.m.constants, []
    locations = table_locations(w)
    if anywhere and consts:
        if len(consts) > 16:
            stop("--example: the example can hold at most 16 tables")
        if entry_pc + 4 * len(fn.words) > base_data:
            stop("--example: the code must end below the addresses that the example uses for its data. Write Example.lean by hand")
    if consts:
        named = "[" + ", ".join(f"{t.name}_" for t in consts) + "]"
        kind = f"SatisfiableWith [] 0#64 {named} code"
        extra = sorted({4096 * p for at_, raw in locations.values() for p in range(at_ // 4096, (at_ + len(raw) - 1) // 4096 + 1)})
        for n, (at_, raw) in locations.items():
            if at_ < STOP + 4 or at_ + len(raw) > START:
                stop(f"--example: {n} stands at {at_:#x}. The example call is supported for constants from {STOP + 4:#x} to {START:#x}: write Example.lean by hand")
    large = call or total > 4096
    use_pages = not signed and (call or total > 64)     # Byte by byte the kernel walks the page tables for each byte: 2048 bytes take 11 GB, by pages 3.
    if total > 1 << 17:
        stop(f"the example call would have {total} bytes of data. {1 << 17} are supported: give a smaller length with --value")
    sp = base_data + -(-total // 16) * 16 + N if call else SP            # The lent stack bytes lie behind the data.
    room = sp - base_data if call else total
    m, out = w.m, []
    data = bytearray(b"\xEE" * total)
    for t in w.all:
        o = at[t.name] - base_data
        if t.struct:
            for f, b, off in t.struct.fields:
                copies = t.struct.counts.get(f, 1)
                data[o + off:o + off + b*copies] = (values[t.name, f] % (1 << 8 * b)).to_bytes(b, "little") * copies
        else:
            for i, x in enumerate(items[t.name]):
                data[o + t.size * i:o + t.size * (i + 1)] = x.to_bytes(t.size, "little")
    n, words = len(fn.words), ", ".join(f"{x:#010x}" for x in fn.words)
    registers = "(Vector.replicate 31 (0 : BitVec 64))"
    for r, x in sorted(regs.items()):
        registers = f"({registers}.setIfInBounds {r} {x:#x})"
    registers += ".setIfInBounds 30 stopPC"
    pages = list(range(base_data // 4096, (base_data + max(room, 1) - 1) // 4096 + 1))
    word = lambda o, b: f"{int.from_bytes(data[o:o + b], 'little'):#x}#({b} * 8)"
    code = [(entry_pc, fn.words), *((shift + g.pc, g.words) for _, g in others)]
    code_ref = f"(code {EXAMPLE_BASE:#x})" if anywhere else "code"
    names = [code_ref, *(f"(OpenDoor.{c}.code {EXAMPLE_BASE:#x})" if anywhere else f"OpenDoor.{c}.code" for c, _ in others)]
    reach = ", ".join(names[1:])
    plan_ref = "allPlan" if others else (f"(accessPlan {EXAMPLE_BASE:#x})" if anywhere else "accessPlan")
    long = long_code.applies(len(fn.words), signed, others)
    programs = long_code.branch(entry_pc, len(fn.words)) if long else " else\n  ".join(f"if {pc} ≤ i ∧ i < {pc + 4 * len(ws)} then wordByte [{', '.join(f'{x:#010x}' for x in ws)}] (i - {pc})" for pc, ws in code)
    programs += "".join(f" else\n  if {at_} ≤ i ∧ i < {at_ + len(raw)} then {n}_.bytes[i - {at_}]?.getD 0" for n, (at_, raw) in locations.items())
    if large:       # Field by field.
        spots = [(at[t.name] + o + b*i, b, values[t.name, f] % (1 << 8 * b)) for t in w.all if t.struct
                 for f, b, o in t.struct.fields for i in range(t.struct.counts.get(f, 1))]
        spots += [(at[t.name] + t.size * i, t.size, x) for t in w.all if not t.struct for i, x in enumerate(items[t.name])]
        stored = "/-- What the structs and arrays of this call hold. All other bytes are 0. -/\ndef spots : List (Nat × Nat × Nat) := [" + ", ".join(f"({a}, {b}, {x:#x})" for a, b, x in spots) + "]"
        shows = "((spots.find? fun p => decide (p.1 ≤ i ∧ i < p.1 + p.2.1)).elim 0 fun p => BitVec.ofNat 8 (p.2.2 >>> (8 * (i - p.1))))"
    else:
        stored = f"/-- All data as one number: the kernel finds a byte with one shift. -/\ndef stored : BitVec ({total} * 8) := {word(0, total)}"
        shows = f"if {base_data} ≤ i ∧ i < {base_data + total} then stored.extractLsb' (8 * (i - {base_data})) 8 else 0"
    if others:
        counts = [len(ws) for _, ws in code]
        if len(set(counts)) == len(counts):
            conds = [f"t.count = {k}" for k in counts[:-1]]
        else:
            conds = []
            for j, (_, ws) in enumerate(code[:-1]):
                same = [w for _, w in code[j + 1:] if len(w) == len(ws)]
                if not same:
                    conds.append(f"t.count = {len(ws)}")
                else:
                    diff = []
                    for other in same:
                        idx = next((i for i, (a, b) in enumerate(zip(ws, other)) if a != b), None)
                        if idx is None:
                            stop("--example: two of these functions have identical instructions. That is not supported yet: write Example.lean by hand")
                        if idx not in diff:
                            diff.append(idx)
                    conds.append(" ∧ ".join([f"t.count = {len(ws)}", *(f"t.words {i} = {ws[i]:#010x}" for i in diff)]))

        def pick(what):
            return " else ".join(f"if {c} then {n}.{what}" for c, n in zip(conds, names)) + f" else {names[-1]}.{what}"
        texts = ", ".join(f"{n}.text" for n in names)
        placed = [f"""abbrev place (t : Listing.Text) : BitVec 64 := {pick("pc")}
abbrev widths (t : Listing.Text) : Nat → Nat := {pick("width")}
def allPlan : AccessPlan := Layout.plan place widths [{texts}]
theorem fits : Layout.fits place [{texts}] = true := by decide +kernel"""]
        for k, n in enumerate(names):
            mem = "(List.Mem.tail _ " * k + "(List.Mem.head _)" + ")" * k
            placed.append(f"""theorem there{k} : Layout.Placed allPlan machine {n}.pc {n}.text {n}.width :=
  Layout.placed (base := place) (width := widths) (ts := [{texts}]) (t := {n}.text) fits {mem}
    ({plat}.links (bytes := page) (sites := sites) (pc := Layout.pc {n}.pc {n}.text) (words := {n}.text.words) (count := {n}.text.count)
      (ret := stopPC) (by decide +kernel)) (by decide +kernel)""")
        placed.append(f"theorem placed : Claim.Loaded allPlan machine [{', '.join(names)}] := ⟨{', '.join(f'there{k}' for k in range(len(names)))}⟩")
        placed = "\n".join(placed)
    else:
        moved_args = "(by decide) (by decide) " if anywhere else ""
        placed = f"""{long_code.linked(w.name, code_ref) + chr(10) if long else ''}theorem placed : Claim.Loaded {plan_ref} machine [{code_ref}] :=
  OpenDoor.{w.name}.loaded {moved_args}({plat}.links (bytes := page) (sites := sites) (pc := Layout.pc {code_ref}.pc {code_ref}.text) (words := listing.words)
    (count := listing.count) (ret := stopPC) {'code_linked' if long else '(by decide +kernel)'})"""
    lent = f"""
/-- The lent stack bytes: the last {N} of the {room} that may be written. -/
theorem room_ : StackGiven {N} machine start := by
  have all : ByteBudget machine start (start.regs.SP_EL0 - BitVec.ofNat 64 {room}) {room} :=
    {plat}.byteBudget (d := args) {entry_pc}#64 window {base_data} {room} (by decide) (by decide) (by decide +kernel) rfl
  have last := all.slice {(room - N) // 16} {N} (by decide)
  rw [stackPointer] at last
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [below, stackPointer]
    exact last
  · rw [stackPointer]; decide
  · rw [stackPointer]; decide
  · rw [stackPointer]; decide""" if call else ""

    inside_proof = (f"""by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp window).1).2
  simp only [Pac.On.Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h ⊢
  refine ⟨⟨h.1.1, by omega⟩, fun j hj => ?_⟩
  have := h.2 (a - {base_data} + j) (by omega)
  rwa [show {base_data} + (a - {base_data} + j) = a + j by omega] at this""" if signed else "range_part (range_of_output window) low high")
    signing_proofs = f"""
theorem still : seeReset start = start := @Pac.On.Mapping.reset args mapping {entry_pc}#64
theorem signing : Pac.Signing (seeReset start).regs := by
  rw [still]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by unfold IsaWitness.ModelIface.Step.Pac.NotTrapped; decide +kernel⟩
/-- The kernel's switch for signing is on. -/
theorem on : IsaWitness.ModelIface.Step.Pac.switchedOn (seeReset start).regs = true := by
  rw [still]; unfold IsaWitness.ModelIface.Step.Pac.switchedOn; decide +kernel
theorem top : Pac.topBit start = 48 := by
  unfold Pac.topBit; rw [still, @Pac.On.Mapping.cfg args mapping {entry_pc}#64]; decide +kernel
theorem ordinary : ∀ i, Pac.topBit start ≤ i → (start.regs.gpr[30]).getLsbD i = false := by
  intro i hi; rw [top] at hi; rw [link]; change stopPC.getLsbD i = false
  by_cases q : i < 64
  · exact (show ∀ j : Fin 64, 48 ≤ j.val → stopPC.getLsbD j.val = false from by decide) ⟨i, q⟩ hi
  · exact BitVec.getLsbD_of_ge _ _ (by omega)""" if signed else ""

    def whole_word(a, size):
        return f"(Versions.pack (fun j => page ({a} + j)) {size})" if large else f"({word(a - base_data, size)})"

    def whole_eq(a):
        return f"(fun j => (Versions.pack_byte (fun j => page ({a} + j)) j.isLt).symm)" if large else "(by decide +kernel)"
    out.append(f"""module
public import OpenDoor.{w.name}.Proof
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput
{'public import CertiFFI.Card.Walk.Pac.Machine' + chr(10) if signed else ''}{'public import CertiFFI.Card.Entry.CallSafety.AssumedExample' + chr(10) if assumes else ''}{'public import CertiFFI.Card.Entry.CallSafety.PlatformConstants' + chr(10) if consts else ''}{'public import CertiFFI.Card.Entry.CallSafety.PlatformPages' + chr(10) if use_pages else ''}{'public import CertiFFI.Card.Entry.CallSafety.PlatformWords' + chr(10) if long else ''}
/-! Written by tools/open_door/memory.py --example: one call that meets every condition of the claim{". With --any-address this gives a run, without Certified" if getattr(w, "loose", ()) else ", including SmallWith" if anywhere and consts else ", and the whole record of the library"}.
Without such a call a claim can be true and empty. -/
@[expose] public noncomputable section
namespace OpenDoor.{w.name}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg arg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace Example
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
{stored}{chr(10) + long_code.lists(fn.words) if long else ''}
def page (i : Nat) : BitVec 8 :=
  {programs} else
  {shows}
def sites : List Nat := {long_code.sites(entry_pc, len(fn.words)) if long else [pc + 4 * i for pc, ws in code for i in range(len(ws))]}
def mapping : {plat}.Mapping := {plat}.mappingFor {f'(sites ++ {extra})' if extra else 'sites'} {base_data} {pages}
abbrev stopPC : BitVec 64 := {STOP:#x}#64
abbrev args : SynCore.Input := ⟨page, {registers}, {sp:#x}, false, {'0#2' if signed else '2#2'}⟩
abbrev start : State := @{plat}.state args mapping {entry_pc}#64
abbrev machine : Env := {plat}.outputEnv page sites stopPC {base_data} {room}
{f'''theorem checked : Pac.On.valid mapping page sites stopPC = true := by decide +kernel
theorem window : mapping.outputOK {base_data} {room} = true := by decide +kernel''' if signed else f'''{long_code.checked(entry_pc, len(fn.words), STOP)}
theorem window : mapping.outputOK {base_data} {room} = true := {'Platform.Linked.Mapping.output_of_pages (by decide +kernel)' if use_pages else 'by decide +kernel'}''' if long else f'''theorem mapped : ({plat}.valid mapping page sites stopPC && mapping.{'outputPagesOK' if use_pages else 'outputOK'} {base_data} {room}) = true := by decide +kernel
theorem checked : {plat}.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK {base_data} {room} = true := {'Platform.Linked.Mapping.output_of_pages ' if use_pages else ''}(Bool.and_eq_true_iff.mp mapped).2'''}
theorem inside {{a n : Nat}} (low : {base_data} ≤ a) (high : a + n ≤ {base_data} + {room}) : mapping.rangeOK a n = true :=
  {inside_proof}
theorem safe : machine.Safe := by
  apply {plat}.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ {base_data} ∨ {base_data} + {room} ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
{placed}
theorem entered : At machine (Layout.pc {code_ref}.pc {code_ref}.text 0) start := by
  have entry : Layout.pc {code_ref}.pc {code_ref}.text 0 = BitVec.ofNat 64 {entry_pc} := by decide +kernel
  rw [entry]
  exact {plat}.initialAt (d := args) (m := mapping) (i := {entry_pc}) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = {registers} := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = {sp}#64 := rfl{signing_proofs}{lent}{file_proof(w, fn, code, named) if consts else ''}
theorem bytes_ {{a n : Nat}} {{x : BitVec (n * 8)}} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := {plat}.readElement (d := args) mapping {entry_pc}#64 a n x rfl ok eq
theorem readable {{a n : Nat}} {{x : BitVec (n * 8)}} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) : Access.ReadGrant start (BitVec.ofNat 64 a) n :=
  ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩
theorem writable {{a n : Nat}} {{x : BitVec (n * 8)}} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) (low : {base_data} ≤ a) (some_ : 0 < n)
    (high : a + n ≤ {base_data} + {room}) : Access.WriteGrant machine start (BitVec.ofNat 64 a) n := by
  refine ⟨⟨h.low, h.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact ({plat}.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) {entry_pc}#64 window
      (a + j) 1 (by omega) (by omega)).access
  · exact ({plat}.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) {entry_pc}#64 window
      a n low high).inW""")
    for r, x in sorted(regs.items()):
        out.append(f"""theorem number{r} : arg 64 start {r} = {x:#x}#64 := by
  rw [arg_64 start {r} (by decide), registers]
  decide +kernel""")
    shown = {}
    for t in w.all:
        a, x = at[t.name], t.name
        size = t.struct.size if t.struct else t.size * len(items[x])
        if t.struct:
            if t.reg is not None:
                out.append(f"theorem {x}_there : {x}Block.base start = BitVec.ofNat 64 {a} := number{t.reg}.trans (by decide)")
            else:
                out.append(f"theorem {x}_there : {x}Block.base start = BitVec.ofNat 64 {a} := ({t.of[0]}_given.pointer {t.of[0]}_{t.of[1]}).trans (by decide)")
            held, cells = "trivial", []
            for f, b, o in t.struct.fields:
                v = f"{values[x, f] % (1 << 8 * b):#x}#{8 * b}"
                if count := t.struct.counts.get(f):
                    cells.append(f"Vector.replicate {count} {v}")
                    out.append(f"""theorem {x}_{f} (i : Nat) (hi : i < {count}) :
    Versions.wordView (memory start) ({x}Block.base start + BitVec.ofNat 64 ({o} + {b} * i)) {b}
      ((Vector.replicate {count} {v})[i]) := by
  rw [Vector.getElem_replicate, {x}_there, ← BitVec.ofNat_add]
  have bytes : ∀ k : Fin {count}, ∀ j : Fin {b}, page ({a} + ({o} + {b} * k.val) + j.val) =
      ({v}).extractLsb' (8 * j.val) 8 := by decide +kernel
  exact (bytes_ (a := {a} + ({o} + {b} * i)) (n := {b}) (x := {v}) (inside (by omega) (by omega)) (bytes ⟨i, hi⟩)).bytes""")
                    continue
                cells.append(f"#v[{v}]")
                if not t.fill:
                    out.append(f"""theorem {x}_{f} : Versions.wordView (memory start) ({x}Block.base start + BitVec.ofNat 64 {o}) {b} {v} := by
  rw [{x}_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := {a + o}) (n := {b}) (x := {v}) (inside (by decide) (by decide)) (by decide +kernel)).bytes""")
            for f, *_ in reversed(t.struct.fields):
                held = f"⟨{x}_{f}, {held}⟩" if f in t.struct.counts else f"(Holds.field {x}_{f} {held})"
            shown[x] = f"(some {x}_is)" if t.null else f"{x}_is"
            whole = f"theorem {x}_whole : ReadOK start (memory start) (BitVec.ofNat 64 {a}) {size} {whole_word(a, size)} := bytes_ (inside (by decide) (by decide)) {whole_eq(a)}"
            write_ = f"fun _ => by rw [{x}_there]; exact writable {x}_whole (by decide) (by decide) (by decide)" if t.writes else "fun h => absurd rfl h"
            if t.fill:
                out += [whole, f"def {x}_is : Contents {x}Block.parts := ({', '.join(cells)}, ())", f"""theorem {x}_given : BlockGiven {x}Block machine start {x}_is := by
  refine ⟨?_, ?_, ?_, (fun h => by rcases h with h | h <;> cases h), {write_}⟩
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide"""]
            else:
                out += [whole, f"def {x}_is : Contents {x}Block.parts := ({', '.join(cells)}, ())", f"""theorem {x}_given : BlockGiven {x}Block machine start {x}_is := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, {held}, valid_free _ (by decide) _⟩, {write_}⟩
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide
  · rw [{x}_there]; exact readable {x}_whole"""]
            continue
        k = len(items[x])
        out.append(f"theorem {x}_there : {x}Array.place.address start = BitVec.ofNat 64 {a} := " +
                   (f"number{t.reg}.trans (by decide)" if t.reg is not None else f"({t.of[0]}_given.pointer {t.of[0]}_{t.of[1]}).trans (by decide)"))
        out.append(f"def {x}_is : List (BitVec ({t.size} * 8)) := [{', '.join(f'{v:#x}#{8 * t.size}' for v in items[x])}]")
        if not t.fill:
            for i, v in enumerate(items[x]):
                out.append(f"""theorem {x}_{i} : Versions.wordView (memory start) ({x}Array.place.address start + BitVec.ofNat 64 ({t.size} * {i})) {t.size} {v:#x}#{8 * t.size} := by
  rw [{x}_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := {a + t.size * i}) (n := {t.size}) (x := {v:#x}#{8 * t.size}) (inside (by decide) (by decide)) (by decide +kernel)).bytes""")
        out.append(f"theorem {x}_whole : ReadOK start (memory start) (BitVec.ofNat 64 {a}) {size} {whole_word(a, size)} := bytes_ (inside (by decide) (by decide)) {whole_eq(a)}")
        if len(t.length) == 1:
            count = "rfl"
        elif t.length[0] == "until":
            from tools.open_door import memory_until
            count = memory_until.example_count(t, items[x])
        elif t.length[0] == "end":
            count = f"number{t.length[1]}.trans (by show _ = {x}Array.place.address start + _; rw [{x}_there]; decide)"
        elif t.length[0] == "x":
            _, r, _, f, b, len_signed = t.length
            if f == 1 and b == 64 and not len_signed:
                count = f"(congrArg BitVec.toNat number{r}).trans (by decide)"
            else:
                lemma = "amount_reg_signed" if len_signed else "amount_reg_unsigned"
                conv = "toInt.toNat" if len_signed else "toNat"
                arg_eq = f"number{r}" if b == 64 else f"(arg_of_64 (w := {b}) (by decide) (by decide) number{r})"
                count = f"({lemma}.trans (congrArg (fun z : BitVec {b} => {f} * z.{conv}) {arg_eq})).trans (by decide)"
        else:
            f, s, g, len_signed = t.length
            own = w.thing(s)
            o, b = next((o, b) for y, b, o in own.struct.fields if y == g)
            if len_signed:
                count = f"(amount_stored_signed {s}_given {s}_{g}).trans (by decide)"
            elif f == 1:
                count = (f"by\n    show (if {s}Block.base start = 0 then 0 else (number (memory start) ({s}Block.base start + BitVec.ofNat 64 {o}) {b}).toNat) = {k}\n"
                         f"    rw [ite_eq_right {s}_given.some, number_of_view {s}_{g}]; decide")
            else:
                count = f"(amount_length {s}_given {s}_{g}).trans (by decide)"
        write_ = f"fun _ => by rw [{x}_there]; exact writable {x}_whole (by decide) (by decide) (by decide)" if t.writes else "fun h => absurd rfl h"
        shown[x] = f"{x}_is"
        if t.fill:
            out.append(f"""theorem {x}_given : ArrayGiven {x}Array machine start {x}_is := by
  refine ⟨{count}, ?_, ?_, (fun h => by rcases h with h | h <;> cases h), {write_}⟩
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide""")
        else:
            out.append(f"""theorem {x}_given : ArrayGiven {x}Array machine start {x}_is := by
  refine ⟨{count}, ?_, ?_, fun _ => ⟨?_, ?_⟩, {write_}⟩
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide
  · rw [{x}_there]; exact readable {x}_whole
  · intro i hi
    have small : i < {k} := hi
    match i, small with
""" + "\n".join(f"    | {i}, _ => exact {x}_{i}" for i in range(k))
                + (f"\n    | more + {k}, no => exact absurd no (by omega)" if k > 15 else ""))      # From 16 cases on Lean does not see by itself that none is missing.
    xs = "(" + ", ".join([shown[t.name] for t in m.structs] + ["()"]) + ")"
    ys = "(" + ", ".join([shown[t.name] for t in m.arrays] + ["()"]) + ")"
    area = [(t.writes, w.lean(t) + (".base s" if t.struct else ".place.address s"), at[t.name], t.struct.size if t.struct else t.size * len(items[t.name]), t.name) for t in w.all]
    apart = f"rw [there]; show ApartAll _ (⟨true, below s {N}, {N}⟩ :: _); rw [below, sp]; exact apart_below (by decide +kernel)" if call else "rw [there]; exact apart_sorted (by decide +kernel)"
    if consts:
        apart = f"rw [there]; show ApartAll _ (⟨true, below s {N}, {N}⟩ :: _); rw [below, sp]; exact Platform.Linked.apart_known (by decide +kernel)"
    from tools.open_door.memory import req_numbers
    req_narrow = [(nm, b, r) for nm, b, r in req_numbers(m) if b < 64]
    known = sorted({r for _, _, r in m.numbers} | {w.thing(a).reg for a in w.starts if not w.thing(a).of})
    all_ = "⟨" + ", ".join([f"{t.name}_given" for t in m.structs] + ["trivial"]) + "⟩" if m.structs else "trivial"
    supply = "⟨" + ", ".join([f"{t.name}_given" for t in m.arrays] + ["trivial"]) + "⟩" if m.arrays else "trivial"
    narrow = ''.join(f'\n  have n{r}_{b} : arg {b} s {r} = {regs[r] & ((1 << b) - 1):#x}#{b} := (arg_low s {r} (by decide) (by decide)).trans (by rw [← arg_64 s {r} (by decide), n{r}]; decide)' for _, b, r in req_narrow) if m.position or m.requires else ''
    allowed_proof = f"""by{narrow}
  simp only [allowed, view{''.join(f', {a}Start' for a in w.starts)}{''.join(f', n{r}' for r in known)}{''.join(f', n{r}_{b}' for _, b, r in req_narrow)}]
  decide +kernel""" if m.position or m.requires else 'trivial'
    out.append(f"""def structs_ : Ins blocks := {xs}
def arrays_ : Rows arrays := {ys}
/-- The state is a variable here: Lean must not unfold the whole start state. -/
theorem areas_ {{s : State}} {' '.join(f'({n}_at_ : {b} = BitVec.ofNat 64 {a})' for _, b, a, _, n in area)} :
    areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [{', '.join(f'⟨{str(wr).lower()}, BitVec.ofNat 64 {a}, {z}⟩' for wr, _, a, z, _ in area)}] := by
  show [{', '.join(f'(⟨{str(wr).lower()}, {b}, {z}⟩ : Area)' for wr, b, _, z, _ in area)}] = _
  rw [{', '.join(f'{n}_at_' for *_, n in area)}]
theorem allowed_ {{s : State}} {' '.join(f'(n{r} : arg 64 s {r} = {regs[r]:#x}#64)' for r in known)} : allowed s structs_ arrays_ := {allowed_proof}
end Example
open Example""")
    # Outside of `Example`: Memory.lean has a theorem of the same name for a struct that may be NULL.
    there_ = " ".join(("Example." if t.struct and t.null else "") + f"{t.name}_there" for t in w.all)
    # Certified asks for Code.aligned. With --any-address, give the concrete run instead.
    if signed or anywhere or getattr(w, "loose", ()):
        ret_ans = f"Answer.bits {m.returns[1]} 0 {m.returns[0]}" if m.returns else "Answer.void"
        can_sign_ty, can_sign_arg = ("Claim.CanSign s → ", "⟨signing, ordinary⟩ ") if signed else ("", "")
        allowed_arg = f"(allowed_ {' '.join(f'number{r}' for r in known)})"
        small, extra_areas, file_ty, file_arg = "Small", "", "", ""
        small_proof = "⟨ok, ?_⟩"
        if anywhere and consts:
            small = f"SmallWith {named} {code_ref}"
            small_proof = "⟨ok, by decide, ?_⟩"
            extra_areas = f" ++ constantAreas {shift:#x} {named}"
            file_ty = f"(∀ a ∈ ([] : List Assumed), a.Holds {shift:#x} E s) → FileData s {shift:#x} {named} → "
            file_arg = "nofun file_ "
        cond_ty, cond_arg = (f"{small} blocks arrays allowed (fun _ _ _ => {N}) s xs ys", "small_") if anywhere else ("allowed s xs ys", allowed_arg)
        stack_arg = "(fun _ => room_)" if call else "(fun h => absurd rfl h)"
        base_args = f"{EXAMPLE_BASE:#x} (by decide) (by decide) " if anywhere else ""
        small_defs = f"""
theorem small_of {{s : State}} (ok : allowed s structs_ arrays_)
    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [{', '.join(f'⟨{str(wr).lower()}, BitVec.ofNat 64 {a}, {z}⟩' for wr, _, a, z, _ in area)}]) :
    {small} blocks arrays allowed (fun _ _ _ => {N}) s structs_ arrays_ := by
  refine {small_proof}; rw [there]; dsimp only; decide
theorem small_ : {small} blocks arrays allowed (fun _ _ _ => {N}) start structs_ arrays_ :=
  small_of {allowed_arg} (areas_ {there_})""" if anywhere else ""
        out.append(f"""theorem apart_of {{s : State}} (sp : s.regs.SP_EL0 = {sp}#64)
    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [{', '.join(f'⟨{str(wr).lower()}, BitVec.ofNat 64 {a}, {z}⟩' for wr, _, a, z, _ in area)}]) :
    ApartAll [] (⟨true, below s {N}, {N}⟩ :: (areas s blocks structs_ ++ arrayAreas s arrays arrays_{extra_areas})) := by
  {apart}
theorem apart_ : ApartAll [] (⟨true, below start {N}, {N}⟩ :: (areas start blocks structs_ ++ arrayAreas start arrays arrays_{extra_areas})) :=
  apart_of stackPointer (areas_ {there_}){small_defs}
/-- ALL CONDITIONS CAN HOLD TOGETHER: the call of this example meets them. The type is that of `result` with `False` in the place of what
it says about the end, and then `¬`. -/
theorem Example.can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called {code_ref} [{reach}] plan E s <| {can_sign_ty}{file_ty}(∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) →
    ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → {cond_ty} →
    (({N} : Nat) ≠ 0 → StackGiven {N} E s) → ApartAll [] (⟨true, below s {N}, {N}⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys{extra_areas})) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad {plan_ref} machine start placed safe ({plat}.det checked) entered {can_sign_arg}{file_arg}(fun _ h => nomatch h) structs_ {all_} arrays_ {supply} {cond_arg} {stack_arg} apart_ stopLow link
/-- The result is written out: no condition is left. -/
theorem Example.runs : ∃ k t, Run machine k start t ∧
    Recorded {plan_ref} machine (InAreas (⟨true, below start {N}, {N}⟩ :: (areas start blocks structs_ ++ arrayAreas start arrays arrays_{extra_areas}))) k start t ∧
    t.regs._PC = stopPC ∧ ∃ g V, atState start g start.regs.SP_EL0 none V t ∧ KeptAbi false 18 start g ∧
      ({ret_ans}).Holds start g (value {model} start structs_ arrays_).1 (lengths arrays arrays_) ∧
      OthersUnchanged start (⟨true, below start {N}, {N}⟩ :: (areas start blocks structs_ ++ arrayAreas start arrays arrays_{extra_areas})) V ∧
      BlocksAfter start V blocks structs_ (value {model} start structs_ arrays_).2.1 ∧
      ArraysAfter start V arrays arrays_ (value {model} start structs_ arrays_).2.2 := by
  obtain ⟨k, t, path, log, stop, g, V, there, kept, ans, _, others, ba, aa⟩ :=
    result {base_args}{plan_ref} machine start placed safe ({plat}.det checked) entered {can_sign_arg}{file_arg}(fun _ h => nomatch h) structs_ {all_} arrays_ {supply}
      {allowed_arg} {stack_arg} apart_ stopLow link
  exact ⟨k, t, path, log, stop, g, V, there, kept, ans, others, ba, aa⟩
end OpenDoor.{w.name}
end
#print axioms OpenDoor.{w.name}.result
#print axioms OpenDoor.{w.name}.Example.runs
#print axioms OpenDoor.{w.name}.Example.can_hold
{'#print axioms OpenDoor.' + w.name + '.Example.on' + chr(10) if signed else ''}""")
        return "\n".join(out)
    if w.vector:
        out.append("""
/-- In this call the program may run vector instructions. -/
theorem Example.enabled : Simd.Enabled start := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    change true = false at h
    cases h
  · intro _ _
    rfl
  · intro _ h
    change true = false at h
    cases h
  · rfl
  · intro h
    change false = true at h
    cases h""")
    far_proof = f"""
  · rw [there]; show LeavesRoom _ _ _ (⟨true, below s {N}, {N}⟩ :: _); rw [below, sp]; exact .of far (by decide +kernel)""" if assumes else ''
    ending = assumed_end(w) if assumes else constants_end(w, model, reach) if consts else f"""/-- ALL CONDITIONS CAN HOLD TOGETHER: the call of this example meets them. The type is that of `result` with `False` in the place of what
it says about the end, and then `¬`. -/
theorem Example.can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [{reach}] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    (({N} : Nat) ≠ 0 → StackGiven {N} E s) → ApartAll [] (⟨true, below s {N}, {N}⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)) →
    {enabled[2]}E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False := by
  intro bad
  obtain ⟨plan, E, s, xs, ys, {"enabled, " if w.vector else ""}loaded, safe, det, start, low, link, inputs, given, supply, ok, _, stack, _, _, apart, _⟩ := Example.satisfiable
  exact bad plan E s loaded safe det start inputs xs given ys supply ok stack apart {"enabled " if w.vector else ""}low link
/-- The whole record of the library: the claim, the check of its header, and one ordinary call. -/
theorem Example.runs : Certified{"Vector" if w.vector else ""} code [{reach}] blocks arrays [] [] false 18 ({f'.bits {m.returns[1]} 0 {m.returns[0]}' if m.returns else '.void'}) [] [] [] allowed (fun _ _ _ => {N}) {N} none (value {model}) where
  sound := by decide +kernel
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl {N}, rfl⟩
  named := fun _ _ h => ⟨(named {model} h).1, (named {model} h).2, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := Example.satisfiable
  works := result"""
    out.append(f"""
theorem satisfiable_of {{plan : AccessPlan}} {{E : Env}} {{s : State}} {f"({enabled[1]}) " if w.vector else ""}(loaded : Claim.Loaded plan E [{', '.join(names)}]) (safe : E.Safe) (det : CodeDet E.code)
    (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (given : All E s blocks structs_)
    (supply : Supply E s arrays arrays_) (ok : allowed s structs_ arrays_) (sp : s.regs.SP_EL0 = {sp}#64){f' (room : StackGiven {N} E s)' if call else ''}{f' (far : E.ret = {STOP:#x}#64)' if assumes else ''}{f' (file : FileData s 0#64 {named})' if consts else ''}
    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [{', '.join(f'⟨{str(wr).lower()}, BitVec.ofNat 64 {a}, {z}⟩' for wr, _, a, z, _ in area)}]) :
    {kind} [{reach}] blocks arrays [] [] allowed (fun _ _ _ => {N}) {N} := by
  refine ⟨plan, E, s, structs_, arrays_, {"enabled, " if w.vector else ""}loaded, safe, det, at0, low, link, {'(fun _ h => nomatch h), ' if assumes else 'file, ' if consts else ''}(fun _ h => nomatch h), given, supply, ok, by rw [sp]; decide,
    {'fun _ => room' if call else 'fun h => absurd rfl h'}, rfl, ?_, ?_, ?_, {'⟨?_, ?_, ?_⟩, ?_' if assumes else '⟨?_, ?_, ?_⟩, nofun' if consts else '?_, ?_, ?_'}⟩{chr(10) + '  all_goals try simp only [show constantAreas 0 [] = [] from rfl, List.append_nil]' if assumes else ''}
  · rw [there]; decide
  · {apart}
  · {apart}
  · rw [there]; decide
  · rw [there]; decide
  · exact {'⟨' + ', '.join(['fun h => by first | decide | (revert h; decide)'] * len(m.arrays) + ['trivial']) + '⟩' if m.arrays else 'trivial'}{far_proof}
theorem Example.satisfiable : {kind} [{reach}] blocks arrays [] [] allowed (fun _ _ _ => {N}) {N} :=
  satisfiable_of {"Example.enabled " if w.vector else ""}placed safe (Platform.Linked.det checked) entered stopLow link {all_} {supply}
    (allowed_ {' '.join(f'number{r}' for r in known)}) stackPointer {'room_ ' if call else ''}{'rfl ' if assumes else 'file_ ' if consts else ''}(areas_ {there_})
{ending}
end OpenDoor.{w.name}
end
#print axioms OpenDoor.{w.name}.result
#print axioms OpenDoor.{w.name}.Example.runs
{'' if assumes or consts else f'#print axioms OpenDoor.{w.name}.Example.can_hold' + chr(10)}""")
    return "\n".join(out)
