# SPDX-License-Identifier: Apache-2.0
"""Join a repeated field-select contract to the recorded call sequence."""
from walk_gen.program import program
import re

from walk_gen.function_binding import indexed_ready, indexed_offsets
from .function_point_return import emit_point_return
from walk_gen.function_lookahead import emit_lookahead, lookahead_pre
from walk_gen.function_entry import lean_header, _camel_name, pointers, require


def _header(imports):
    return lean_header().replace(f"{program().card}.WindowFacts", "\npublic import ".join(imports))


def emit_point_move(plan, source, binding, *, keep=False):
    """Rebuild the original permissions only in the restricted code image."""
    kind, child = binding
    spec = plan.spec
    module, decl = source
    name, c = _camel_name(spec.symbol), _camel_name(child)
    require(re.fullmatch(r"[A-Z]\w*", kind) and module == f"EC.{kind}Cmov"
            and decl == f"EC.{spec.symbol}_contract", "unexpected point adapter")
    require(plan.calls and all(s == child for _, s in plan.calls) and
            len(plan.returns) == 1 and not spec.loops and plan.depth == spec.frame,
            "expected a repeated leaf call sequence")
    size = spec.buffers[0].size
    require([(b.reg,b.mode,b.align,b.size,b.active) for b in spec.buffers] ==
            [(0,"rw",8,size,"True"),(1,"r",8,size,"True")] and
            [(x.reg,x.bits) for x in spec.scalars] == [(2,64)] and
            size - 32*len(plan.calls) in (0,8), "unexpected point layout")
    end, = plan.returns
    ns = f"{program().card}.Standalone.{name}"
    transfer = "(cmovAccessStop ret)"
    for _ in plan.calls[1:]:
        transfer = f"(And.imp (cmovAccessStop ret) {transfer})"
    calls = ""
    for pc, _ in plan.calls:
        calls += f"""
    (blockSite (code.stoppedBl bl_{pc} (away.here {pc} (by decide))
        (away.in{c}.here 0 (by decide)))
      (away.in{c}.lookup code 0 (by decide))
      (resumeStop ⟨_,code _ _ continuation_{pc}⟩ (by
        have eq : pc_{pc} + 4#64 = Live.loc {pc+1} := by
          unfold pc_{pc} Live.loc Live.origin
          rw [BitVec.add_assoc]
          rfl
        change pc_{pc} + 4#64 ≠ stop
        rw [eq]
        exact away.here _ (by decide))))"""
    state = " {B : State → Prop}" if keep else ""
    pre = "B" if keep else "(fun _ => True)"
    post = "\n    (ready : ∀ t, Mapped P t → Sequence.Kept s t → B t)" if keep else ""
    consume = "consumeKept (s₀ := s)" if keep else "consume"
    ready = "ready" if keep else "(fun _ _ => trivial)"
    return _header([ns+"Epilogue", f"{program().card}.StoppedCalls",
                    "CertiFFI.Card.Entry.FunctionalAdapter", f"{program().kernel}.{module}"]) + f"""
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export EC OSWitness.Linux
open IsaWitness.Std.Translate KitMem IsaWitness.Release.Export.KitMem

abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count,
    plan (Live.loc i) = some ({name}.operands i,8)

abbrev Input (E : Env) (z : Args) (s : State) (r a : {kind}Val) :=
  {kind}CmovPre E 0 (CmovAccess E) z.p0 z.p1 s ∧
  {kind}MemAt s z.p0 r ∧ {kind}MemAt s z.p1 a

abbrev Result (z : Args) (s : State) (r a : {kind}Val) (t : State) :=
  {kind}MemAt t z.p0 ({kind.lower()}CmovVal r a z.x2) ∧ CalleeSavedEq s t ∧
  MemAgreeOn (fun q => Untagged q ∧ ¬ InRange z.p0 {size} q ∧
    ¬ InStackScratch s.regs.SP_EL0 {plan.depth} q) s t

variable {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{s : State}} {{stop : VA}}

private theorem restrictEntry (h : {kind}CmovPre E 0 (CmovAccess E) z.p0 z.p1 s)
    (ne : gprAt s 30 ≠ stop) :
    {kind}CmovPre (stopAt E stop) 0 (CmovAccess (stopAt E stop)) z.p0 z.p1 s := by
  have nested := h.fePreCalls
  have mapped := resumeStop h.retMapped ne
  cases h
  constructor <;> first
    | assumption
    | apply writeOKStop.mpr; assumption
    | apply writeNormalStop.mpr; assumption
    | intro t walk ret sp
      exact {transfer} (nested t walk (resumeLive ret) sp)

theorem sameRun{state} {{plan : AccessPlan}} {{r a : {kind}Val}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (clear : Live.Clear z.lr) (away : Live.Clear stop) (ne : z.lr ≠ stop)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w)
    (rows : Placed plan) (child : Standalone.{c}.Placed plan)
    (next : Timed 1 E z.lr stop {pre} (fun _ => True)){post}
    (h : Ready E P z s) (input : Input E z s r a) (start : At E (Live.loc 0) s) :
    ∃ n t, Run E n s t ∧ At E z.lr t ∧ (Mapped P t ∧ Result z s r a t) ∧
      Recorded plan E P n s t := by
  have sg := stopAt_safe good stop
  have sd := stopAt_det det stop
  have fn := {decl} sg sd (away.code code) (away.lookup code {end} (by decide)){calls}
    (linkedCmov sg sd (base {c}.listing) (away.in{c}.lookup code))
    s z.lr z.p0 z.p1 z.x2 r a
    (fun q => Untagged q ∧ ¬ InRange z.p0 {size} q ∧ ¬ InStackScratch s.regs.SP_EL0 {plan.depth} q)
    (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)
  have lr : gprAt s 30 = z.lr := (gprAt_eq_getElem (by decide)).trans h.lr
  have pre := restrictEntry (z := z) input.1 (show gprAt s 30 ≠ stop by rw [lr]; exact ne)
  apply Sequence.{consume} (a := z) k good det code clear low cont rows child
    (attachContract fn) (away.here 0 (by decide)) ne next {ready} s start
  refine ⟨h,{"rfl," if keep else ""}rfl,pre,?_,?_,?_,lr,input.2⟩
  · rw [gprAt_eq_getElem (by decide)]; exact h.reg0
  · rw [gprAt_eq_getElem (by decide)]; exact h.reg1
  · rw [gprAt_eq_getElem (by decide)]; simpa using h.scalar2

end {ns}
end
"""


def emit_move_sites(parent, plan, rows, binding, *, keep=False):
    """Discharge lookahead using the first resumed instruction of each caller."""
    kind, leaf = binding
    name, c, inner = map(_camel_name, (parent.spec.symbol, plan.spec.symbol, leaf))
    ns = f"{program().card}.Standalone.{name}.Incoming.{c}"
    imports = [f"{program().card}.Standalone.{name}To{c}", f"{program().card}.Standalone.{c}Placed",
               f"{program().card}.Standalone.{inner}Placed", f"{program().card}.Standalone.{c}Clear",
               "CertiFFI.Card.Walk.Continuation"]
    chain = keep and kind == "Gej"
    if chain:
        imports.append(f"{program().card}.PointReturn")
    text = _header(imports) + f"""
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export CT0Route OSWitness.Linux
open Standalone.{c} IsaWitness.Std.Translate KitMem
"""
    sites = [i for i, child in parent.calls if child == plan.spec.symbol]
    require(sites, "expected incoming call sites")
    for pc in sites:
        row = rows[pc+1]
        require(pc+2 < len(rows) and rows[pc].tag == "bl" and
                (keep or (row.tag == "addImm" and row.fields[1] < 31)),
                "need a single GPR ADD and its successor")
        if parent.spec.loops and indexed_offsets(parent.spec, plan.spec, rows, pc,
                                                  pointers(parent.spec, rows, pc, parent.depth)):
            text += indexed_ready(parent, plan, rows, pc)
        extra, look, ready = emit_lookahead(row, depth=plan.depth, parent=parent, rows=rows, pc=pc)
        pre = lookahead_pre(row)
        specify = f" (B := {pre})" if keep else ""
        ready_arg = f" {ready}" if keep else ""
        for what, addr in (("clear", f"pc_{pc} + 4#64"), ("away", f"pc_{pc} + 4#64 + 4#64")):
            text += f"""
private theorem {what}_{pc} : Standalone.{c}.Live.Clear ({addr}) := by
  exact Standalone.{c}.Live.clearAt _ (by decide +kernel)
"""
        text += f"""
theorem site_{pc} {{E : Env}} {{P : VA → Prop}} {{ctx : Context}} {{s : State}}
    {{z : Standalone.{c}.Args}} {{r a : EC.{kind}Val}} (hc : ctx.base = Shared.base)
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (lr : z.lr = pc_{pc} + 4#64) (h : Standalone.{c}.Ready E P z s){extra}
    (input : Input E z s r a) (start : At E (Standalone.{c}.Live.loc 0) s) :
    ∃ n t, Run E n s t ∧ At E z.lr t ∧ (Mapped P t ∧ Result z s r a t) ∧
      Recorded (Indexed.access ctx) E P n s t := by
  have mem := code _ _ continuation_{pc}
  have post : E.code (pc_{pc} + 4#64 + 4#64) ({name}.words {pc+2}) := by
    unfold pc_{pc}
    rw [BitVec.add_assoc,BitVec.add_assoc]
    exact code _ _ (Standalone.{name}.textCode {pc+2} (by decide))
{look}
  exact sameRun{specify} k good det code (by rw [lr]; exact clear_{pc}) away_{pc}
    (by rw [lr]; by_distance) (by rw [lr]; by_distance) (by rw [lr]; exact ⟨_,mem⟩)
    (Standalone.{c}.placedIndexed hc) (Standalone.{inner}.placedIndexed hc)
    (by rw [lr]; exact look){ready_arg} h input start
"""
        if chain:
            text += emit_point_return(name, pc, plan, [c, inner], extra, look, pre, ready,
                                      move=True)
    return text + f"end {ns}\nend\n"
