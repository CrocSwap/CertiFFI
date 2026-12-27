# SPDX-License-Identifier: Apache-2.0
"""One call that meets every condition of the claim of memory.py, and with it the whole record `Certified`.

The structs and arrays lie one behind the other from 2^32 on, each pointer leads to its area, a length is 3, a position is 1.
Lean proves that this call meets the conditions, so nothing here is trusted. `--value l.cap=5` sets another number.
"""
START = 1 << 32
STOP = 0x3000
SP = 0x2000


def numbers(w, given):
    """The addresses, the fields, the elements and the argument registers of the call."""
    from tools.open_door.memory import stop
    m, at, here, count = w.m, {}, START, {}
    values, regs = {}, {}
    for t in m.structs:
        for k, (f, b, _) in enumerate(t.struct.fields):
            values[t.name, f] = given.pop(f"{t.name}.{f}", k + 1)
    for i, (n, b, r) in enumerate(m.numbers):
        regs[r] = given.pop(n, i + 5)
    for t in m.arrays:
        if len(t.length) == 1:
            count[t.name] = t.length[0]
        elif t.length[0] == "x":
            regs[t.length[1]] = count[t.name] = 3
            for n, b, r in m.numbers:
                if r == t.length[1] and n in w.asked:
                    regs[r] = count[t.name] = w.asked[n]
        else:
            k, s, f = t.length
            if f"{s}.{f}" not in w.asked:
                values[s, f] = 3
            count[t.name] = k * values[s, f]
    if given:
        stop(f"--value {sorted(given)[0]}: the memory line has no such number")
    for t in w.all:
        here = -(-here // 16) * 16
        at[t.name] = here
        here += t.struct.size if t.struct else t.size * count[t.name]
        if t.reg is not None:
            regs[t.reg] = at[t.name]
        else:
            values[t.of] = at[t.name]
    for (s, f), a in m.position.items():
        k = w.asked.get(f"{s}.{f}", min(1, count[a]))
        values[s, f] = at[a] + w.thing(a).size * k
    return at, values, {n: [(7 * i + 9) % 256 for i in range(c)] for n, c in count.items()}, regs, here - START


def write(w, fn, asked, model="model"):
    from tools.open_door.memory import stop
    w.asked = dict(asked)
    at, values, items, regs, total = numbers(w, dict(asked))
    if total > 4096:
        stop(f"the example call would have {total} bytes of data. 4096 are supported: give a smaller length with --value")
    m, out = w.m, []
    data = bytearray(b"\xEE" * total)
    for t in w.all:
        o = at[t.name] - START
        if t.struct:
            for f, b, off in t.struct.fields:
                data[o + off:o + off + b] = (values[t.name, f] % (1 << 8 * b)).to_bytes(b, "little")
        else:
            for i, x in enumerate(items[t.name]):
                data[o + t.size * i:o + t.size * (i + 1)] = x.to_bytes(t.size, "little")
    n, words = len(fn.words), ", ".join(f"{x:#010x}" for x in fn.words)
    registers = "(Vector.replicate 31 (0 : BitVec 64))"
    for r, x in sorted(regs.items()):
        registers = f"({registers}.setIfInBounds {r} {x:#x})"
    registers += ".setIfInBounds 30 stopPC"
    pages = list(range(START // 4096, (START + max(total, 1) - 1) // 4096 + 1))
    word = lambda o, b: f"{int.from_bytes(data[o:o + b], 'little'):#x}#({b} * 8)"
    out.append(f"""import OpenDoor.{w.name}.Proof
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import CertiFFI.Card.Entry.CallSafety.KnownCall
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput

/-! Written by tools/open_door/memory.py --example: one call that meets every condition of the claim, and the whole record of the library.
Without such a call a claim can be true and empty. -/
noncomputable section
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
/-- All data as one number: the kernel finds a byte with one shift. -/
def stored : BitVec ({total} * 8) := {word(0, total)}
def page (i : Nat) : BitVec 8 :=
  if {fn.pc} ≤ i ∧ i < {fn.pc + 4 * n} then wordByte [{words}] (i - {fn.pc}) else
  if {START} ≤ i ∧ i < {START + total} then stored.extractLsb' (8 * (i - {START})) 8 else 0
def sites : List Nat := {[fn.pc + 4 * i for i in range(n)]}
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites {START} {pages}
abbrev stopPC : BitVec 64 := {STOP:#x}#64
abbrev args : SynCore.Input := ⟨page, {registers}, {SP:#x}, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping {fn.pc}#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC {START} {total}
theorem mapped : (Platform.Linked.valid mapping page sites stopPC && mapping.outputOK {START} {total}) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK {START} {total} = true := (Bool.and_eq_true_iff.mp mapped).2
theorem inside {{a n : Nat}} (low : {START} ≤ a) (high : a + n ≤ {START} + {total}) : mapping.rangeOK a n = true :=
  range_part (range_of_output window) low high
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ {START} ∨ {START} + {total} ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem placed : Claim.Loaded accessPlan machine [code] :=
  OpenDoor.{w.name}.loaded (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words)
    (count := listing.count) (ret := stopPC) (by decide +kernel))
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 {fn.pc} := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := {fn.pc}) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = {registers} := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = {SP}#64 := rfl
theorem bytes_ {{a n : Nat}} {{x : BitVec (n * 8)}} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping {fn.pc}#64 a n x rfl ok eq
theorem readable {{a n : Nat}} {{x : BitVec (n * 8)}} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) : Access.ReadGrant start (BitVec.ofNat 64 a) n :=
  ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩
theorem writable {{a n : Nat}} {{x : BitVec (n * 8)}} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) (low : {START} ≤ a) (some_ : 0 < n)
    (high : a + n ≤ {START} + {total}) : Access.WriteGrant machine start (BitVec.ofNat 64 a) n := by
  refine ⟨⟨h.low, h.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) {fn.pc}#64 window
      (a + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) {fn.pc}#64 window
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
                cells.append(f"#v[{v}]")
                out.append(f"""theorem {x}_{f} : Versions.wordView (memory start) ({x}Block.base start + BitVec.ofNat 64 {o}) {b} {v} := by
  rw [{x}_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := {a + o}) (n := {b}) (x := {v}) (inside (by decide) (by decide)) (by decide +kernel)).bytes""")
            for f, *_ in reversed(t.struct.fields):
                held = f"(Holds.field {x}_{f} {held})"
            shown[x] = f"(some {x}_is)" if t.null else f"{x}_is"
            whole = f"theorem {x}_whole : ReadOK start (memory start) (BitVec.ofNat 64 {a}) {size} ({word(a - START, size)}) := bytes_ (inside (by decide) (by decide)) (by decide +kernel)"
            write_ = f"fun _ => by rw [{x}_there]; exact writable {x}_whole (by decide) (by decide) (by decide)" if t.writes else "fun h => absurd rfl h"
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
        for i, v in enumerate(items[x]):
            out.append(f"""theorem {x}_{i} : Versions.wordView (memory start) ({x}Array.place.address start + BitVec.ofNat 64 ({t.size} * {i})) {t.size} {v:#x}#{8 * t.size} := by
  rw [{x}_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := {a + t.size * i}) (n := {t.size}) (x := {v:#x}#{8 * t.size}) (inside (by decide) (by decide)) (by decide +kernel)).bytes""")
        out.append(f"theorem {x}_whole : ReadOK start (memory start) (BitVec.ofNat 64 {a}) {size} ({word(a - START, size)}) := bytes_ (inside (by decide) (by decide)) (by decide +kernel)")
        if len(t.length) == 1:
            count = "rfl"
        elif t.length[0] == "x":
            count = f"(congrArg BitVec.toNat number{t.length[1]}).trans (by decide)"
        else:
            f, s, g = t.length
            own = w.thing(s)
            o, b = next((o, b) for y, b, o in own.struct.fields if y == g)
            count = (f"by\n    show (if {s}Block.base start = 0 then 0 else (number (memory start) ({s}Block.base start + BitVec.ofNat 64 {o}) {b}).toNat) = {k}\n"
                     f"    rw [ite_eq_right {s}_given.some, number_of_view {s}_{g}]; decide" if f == 1 else
f"(amount_length {s}_given {s}_{g}).trans (by decide)")
        write_ = f"fun _ => by rw [{x}_there]; exact writable {x}_whole (by decide) (by decide) (by decide)" if t.writes else "fun h => absurd rfl h"
        shown[x] = f"{x}_is"
        out.append(f"""theorem {x}_given : ArrayGiven {x}Array machine start {x}_is := by
  refine ⟨{count}, ?_, ?_, fun _ => ⟨?_, ?_⟩, {write_}⟩
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide
  · rw [{x}_there]; exact readable {x}_whole
  · intro i hi
    have small : i < {k} := hi
    match i, small with
""" + "\n".join(f"    | {i}, _ => exact {x}_{i}" for i in range(k)))
    xs = "(" + ", ".join([shown[t.name] for t in m.structs] + ["()"]) + ")"
    ys = "(" + ", ".join([shown[t.name] for t in m.arrays] + ["()"]) + ")"
    area = [(t.writes, w.lean(t) + (".base s" if t.struct else ".place.address s"), at[t.name], t.struct.size if t.struct else t.size * len(items[t.name]), t.name) for t in w.all]
    known = sorted({r for _, _, r in m.numbers} | {w.thing(a).reg for a in w.starts if not w.thing(a).of})
    all_ = "⟨" + ", ".join([f"{t.name}_given" for t in m.structs] + ["trivial"]) + "⟩" if m.structs else "trivial"
    supply = "⟨" + ", ".join([f"{t.name}_given" for t in m.arrays] + ["trivial"]) + "⟩" if m.arrays else "trivial"
    out.append(f"""def structs_ : Ins blocks := {xs}
def arrays_ : Rows arrays := {ys}
/-- The state is a variable here: Lean must not unfold the whole start state. -/
theorem areas_ {{s : State}} {' '.join(f'({n}_at_ : {b} = BitVec.ofNat 64 {a})' for _, b, a, _, n in area)} :
    areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [{', '.join(f'⟨{str(wr).lower()}, BitVec.ofNat 64 {a}, {z}⟩' for wr, _, a, z, _ in area)}] := by
  show [{', '.join(f'(⟨{str(wr).lower()}, {b}, {z}⟩ : Area)' for wr, b, _, z, _ in area)}] = _
  rw [{', '.join(f'{n}_at_' for *_, n in area)}]
theorem allowed_ {{s : State}} {' '.join(f'(n{r} : arg 64 s {r} = {regs[r]:#x}#64)' for r in known)} : allowed s structs_ arrays_ := {f"""by
  simp only [allowed, view{''.join(f', {a}Start' for a in w.starts)}{''.join(f', n{r}' for r in known)}]
  decide +kernel""" if m.position or m.requires else 'trivial'}
end Example
open Example

theorem satisfiable_of {{plan : AccessPlan}} {{E : Env}} {{s : State}} (loaded : Claim.Loaded plan E [code]) (safe : E.Safe) (det : CodeDet E.code)
    (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (given : All E s blocks structs_)
    (supply : Supply E s arrays arrays_) (ok : allowed s structs_ arrays_) (sp : s.regs.SP_EL0 = {SP}#64)
    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [{', '.join(f'⟨{str(wr).lower()}, BitVec.ofNat 64 {a}, {z}⟩' for wr, _, a, z, _ in area)}]) :
    Satisfiable code [] blocks arrays [] [] allowed (fun _ _ _ => 0) 0 := by
  refine ⟨plan, E, s, structs_, arrays_, loaded, safe, det, at0, low, link, (fun _ h => nomatch h), given, supply, ok, by rw [sp]; decide,
    fun h => absurd rfl h, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [there]; decide
  · rw [there]; exact apart_sorted (by decide +kernel)
  · rw [there]; exact apart_sorted (by decide +kernel)
  · rw [there]; decide
  · rw [there]; decide
  · exact {'⟨' + ', '.join(['fun h => by first | decide | (revert h; decide)'] * len(m.arrays) + ['trivial']) + '⟩' if m.arrays else 'trivial'}
theorem Example.satisfiable : Satisfiable code [] blocks arrays [] [] allowed (fun _ _ _ => 0) 0 :=
  satisfiable_of placed safe (Platform.Linked.det checked) entered stopLow link {all_} {supply}
    (allowed_ {' '.join(f'number{r}' for r in known)}) stackPointer (areas_ {' '.join(f'{n}_there' for *_, n in area)})
/-- ALL CONDITIONS CAN HOLD TOGETHER: the call of this example meets them. The type is that of `result` with `False` in the place of what
it says about the end, and then `¬`. -/
theorem Example.can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    ((0 : Nat) ≠ 0 → StackGiven 0 E s) → ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False := by
  intro bad
  obtain ⟨plan, E, s, xs, ys, loaded, safe, det, start, low, link, inputs, given, supply, ok, _, stack, _, _, apart, _⟩ := Example.satisfiable
  exact bad plan E s loaded safe det start inputs xs given ys supply ok stack apart low link
/-- The whole record of the library: the claim, the check of its header, and one ordinary call. -/
theorem Example.runs : Certified code [] blocks arrays [] [] false 18 ({f'.bits {m.returns[1]} 0 {m.returns[0]}' if m.returns else '.void'}) [] [] [] allowed (fun _ _ _ => 0) 0 none (value {model}) where
  sound := by decide +kernel
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := fun _ _ h => ⟨(named {model} h).1, (named {model} h).2, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := Example.satisfiable
  works := result
end OpenDoor.{w.name}
end
#print axioms OpenDoor.{w.name}.result
#print axioms OpenDoor.{w.name}.Example.runs
#print axioms OpenDoor.{w.name}.Example.can_hold
""")
    return "\n".join(out)
