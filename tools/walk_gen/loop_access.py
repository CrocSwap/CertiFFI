# SPDX-License-Identifier: Apache-2.0
"""Public count and active input facts for guarded recorded loops."""
from .program import program
import re

from .encodings import require
from .function_entry import lean_header, _camel_name
from .loop_bindings import guard_term


def _zero(row, head, value, rhs):
    require(row.tag == "cbz" and row.fields[0] == 0 and row.fields[2] < 31,
            "need low-word zero guard")
    reg = row.fields[2]
    return f"""
theorem skip{head} (z : Args) (s : State)
    (live : (s.regs.gpr[{reg}].setWidth 32).toNat = {value}) :
    ({guard_term(row)}) ↔ {rhs} := by
  change ((s.regs.gpr[{reg}].setWidth 32 == 0#32) = true) ↔ _
  rw [beq_iff_eq,← BitVec.toNat_inj,live]
  simp
"""


def _full(rows, pc, head, scalar, width):
    row = rows[pc]
    require(pc > 0 and row.tag == "condBranch" and row.fields[1] == 3, "expected LO")
    compare = rows[pc-1]
    require(compare.tag == "subsImm" and compare.fields[:2] == (0,31)
            and compare.fields[3:] == (width,0) and compare.fields[2] < 31,
            "count guard does not compare the block width")
    reg = compare.fields[2]
    fields = "⟨" + ",".join(map(str,compare.fields)) + "⟩"
    return f"""
theorem skip{head} (z : Args) (s : State) (g : Vector VA 31) (base sp : VA)
    (live : (g[{reg}].setWidth 32).toNat = z.x{scalar}.toNat)
    (flags : flagsMatch (some (IsaWitness.Release.Export.KitL1.addSubImmU true {fields}
      (snapRegs base g sp 0#4)).2) s) :
    ({guard_term(row)}) ↔ z.x{scalar}.toNat / {width} = 0 := by
  let fl := (IsaWitness.Release.Export.KitL1.addSubImmU true {fields} (snapRegs base g sp 0#4)).2
  have cmp : condHolds 3#4 fl = decide ((g[{reg}].setWidth 32).toNat < {width}) :=
    (Counter.compare32 {fields} (snapRegs base g sp 0#4) (by decide)).1
  have actual : Conditional.holds 3#4 s.regs.PSTATE = condHolds 3#4 fl := by
    change flagsMatch (some fl) s at flags
    simp only [flagsMatch] at flags
    simp only [Conditional.holds, condHolds, IsaWitness.Release.Export.KitL1.holdsU, snapRegs,
      flags.1, flags.2.1, flags.2.2.1, flags.2.2.2]
  rw [actual,cmp,live,decide_eq_true_eq]
  omega
"""


def _block_progress(plan, rows, edges, scalar, width):
    """A block cursor advances once after each call, then HI tests for more."""
    pc = edges.latch
    block, = [b for b in plan.blocks if b.end == pc+1]
    require(block.start == pc-3 and rows[pc].tag == "condBranch"
            and rows[pc].fields[1] == 8, "expected block countdown and HI")
    sub, advance, compare = rows[pc-3:pc]
    require((sub.tag, advance.tag, compare.tag) == ("subImm", "addImm", "subsImm"),
            "unexpected block cursor instructions")
    count, ptr = sub.fields[1], advance.fields[1]
    require(sub.fields == (0,count,count,width,0)
            and advance.fields == (1,ptr,ptr,width,0)
            and compare.fields == (0,31,count,width-1,0)
            and max(ptr,count) < 31 and ptr != count, "mismatched block cursors")
    b = block.idx
    ns = _camel_name(plan.spec.symbol) + "Blocks"
    return f"""
open {ns} in
theorem blockProgress{edges.head} (z : Args) {{s t : State}} {{base : VA}}
    {{g : Vector VA 31}} {{sp : VA}} {{V : CertiFFI.Card.Walk.Bytes}} {{k : Nat}}
    (live : (g[{count}].setWidth 32).toNat = {width} * (k+1) + z.x{scalar}.toNat % {width})
    (snap : atSnap s (block{b}_out base g sp none V) t) :
    t.regs.gpr[{ptr}] = g[{ptr}] + {width}#64 ∧
    (t.regs.gpr[{count}].setWidth 32).toNat = {width} * k + z.x{scalar}.toNat % {width} ∧
    ({guard_term(rows[pc], 't')} ↔ k ≠ 0) := by
  let fl := b{b}_fl_{pc} base g sp none V
  let out := (block{b}_out base g sp none V).g
  have remaining : (out[{count}].setWidth 32).toNat = {width} * k + z.x{scalar}.toNat % {width} := by
    have bound := (g[{count}].setWidth 32).isLt
    simp (disch := decide) [out,block{b}_out,b{b}_g_{pc},b{b}_g_{pc-1},b{b}_g_{pc-2},
      IsaWitness.Release.Export.KitL1.addSubImmU_val32]
    change ((((g[{count}].setWidth 32) - {width}#32).setWidth 64).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have cmp : condHolds 8#4 fl = decide ({width-1} < (out[{count}].setWidth 32).toNat) := by
    simp only [out,block{b}_out,b{b}_g_{pc},Vector.getElem_setIfInBounds,
      show (31 = {count}) = False by decide, ↓reduceIte]
    exact (Counter.compare32 ⟨0,31,{count},{width-1},0⟩
      (snapRegs (pcAt base {pc-1}) (b{b}_g_{pc-1} base g sp none V) sp 0#4) (by decide)).2.1
  rw [snap.2.1]
  refine ⟨?_,remaining,?_⟩
  · simp (disch := decide) [block{b}_out,b{b}_g_{pc},b{b}_g_{pc-1},b{b}_g_{pc-2},
      IsaWitness.Release.Export.KitL1.addSubImmU_val64]
    have extract (r : Vector VA 31) :
        IsaWitness.Release.Export.KitL1.op64U {ptr}#5 (snapRegs (pcAt base {pc-2}) r sp 0#4) = r[{ptr}] := rfl
    rw [extract]
    simp
    <;> rfl
  · have flags : flagsMatch (some fl) t := snap.2.2.2.1
    simp only [flagsMatch] at flags
    have actual : Conditional.holds 8#4 t.regs.PSTATE = condHolds 8#4 fl := by
      simp only [Conditional.holds,condHolds,IsaWitness.Release.Export.KitL1.holdsU,snapRegs,
        flags.1,flags.2.1,flags.2.2.1,flags.2.2.2]
    rw [actual,cmp,remaining,decide_eq_true_eq]
    omega
"""


def _window(loop, count, ptr, length, off, size):
    return f"""
theorem window{loop.head} {{z : Args}} {{s : State}} {{P : VA → Prop}}
    (h : Ready env P z s) (k : Nat) (active : k < {count}) :
    SpanAt P (z.p{ptr} + BitVec.ofNat 64 ({off})) {size} 1 := by
  have pos : 0 < {length} := by omega
  exact (h.span{ptr} pos).subspan ({off}) (by omega) rfl (Nat.one_dvd _) (Nat.one_dvd _)
"""


def emit_count_access(plan, rows, *, optional=None):
    """Match public counts to dynamic buffers; optional names come from the caller.

    A window is available only on a real iteration. No pointer is required
    when the input is absent or the corresponding loop has zero trips.
    """
    optional = optional or {}
    spec = plan.spec
    require(set(optional) <= {l.head for l in spec.loops}, "unknown optional loop")
    bodies = []
    for region in plan.bind(rows).regions:
        loop = region.loop
        if type(loop.count) is int and loop.head not in optional:
            continue
        e = region.edges
        require(e.guard is not None, "missing public loop guard")
        guard = rows[e.guard]
        count = region.context.count
        if loop.head in optional:
            b, = [b for b in spec.buffers if b.name == optional[loop.head]]
            flag, = [v for v in spec.scalars if b.active == f"{v.name} ≠ 0"]
            require(flag.bits == 32 and b.reg is not None and b.size == loop.count
                    and type(b.size) is int and b.size > 0, "invalid optional byte copy")
            active = f"z.x{flag.reg}.toNat"
            bodies.append(_zero(guard, loop.head, active, f"{active} = 0"))
            bodies.append(f"""
theorem optional{loop.head} {{z : Args}} {{s t : State}} {{P : VA → Prop}}
    (h : Ready env P z s)
    (live : (t.regs.gpr[{guard.fields[2]}].setWidth 32).toNat = {active})
    (enter : ¬ ({guard_term(guard, "t")})) (k : Nat) (bound : k < {count}) :
    s.regs.gpr[{b.reg}] = z.p{b.reg} ∧
    SpanAt P (z.p{b.reg} + BitVec.ofNat 64 ({count}-1-k)) 1 1 ∧
    Apart z.stack {plan.depth} z.p{b.reg} {b.size} := by
  have present : {active} ≠ 0 := fun zero => enter ((skip{loop.head} z t live).mpr zero)
  exact ⟨h.reg{b.reg} present, (h.span{b.reg} present).subspan ({count}-1-k)
    (by omega) rfl (Nat.one_dvd _) (Nat.one_dvd _), h.apart{b.reg} present⟩
""")
            continue
        match = re.fullmatch(r"(\w+)\s*([/%])\s*([1-9]\d*)", loop.count)
        require(match is not None, "expected quotient or remainder")
        name, op, literal = match.groups()
        width = int(literal)
        scalar, = [v for v in spec.scalars if v.name == name]
        b, = [b for b in spec.buffers if b.size == name and b.active == "True"]
        require(b.reg is not None and scalar.bits == 32, "expected public low-word length")
        length = f"z.x{scalar.reg}.toNat"
        index = f"({count}-1-k)"
        if op == "/":
            bodies.append(_full(rows, e.guard, loop.head, scalar.reg, width))
            bodies.append(_block_progress(plan, rows, e, scalar.reg, width))
            off, size = f"{width} * {index}", width
        else:
            bodies.append(_zero(guard, loop.head, count, f"{count} = 0"))
            off, size = f"{width} * ({length} / {width}) + {index}", 1
        bodies.append(_window(loop, count, b.reg, length, off, size))
    require(bodies, "no public count bindings")
    name = _camel_name(spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    imports = (f"{ns}Entry", f"{program().gen}.{name}Blocks",
               "CertiFFI.Card.Walk.Compare", "CertiFFI.Card.Walk.WordResult",
               "CertiFFI.Card.Entry.AccessSpan")
    header = lean_header().replace(f"public import {program().card}.WindowFacts",
                            "\n".join("public import " + m for m in imports))
    return header + f"""
namespace {ns}.PublicCounts
open FunctionEntry (env)
open CertiFFI.Card.Rules.Release.Export IsaWitness.Forms.Impl.Forms
{''.join(bodies)}
end {ns}.PublicCounts
end
"""
