# SPDX-License-Identifier: Apache-2.0
"""Join a point operation to its recorded calls and real continuations."""
from walk_gen.program import program
import re

from walk_gen.function_chain import chain_children
from walk_gen.function_entry import lean_header, _camel_name, require
from .function_point_return import emit_point_return
from walk_gen.function_lookahead import emit_lookahead, lookahead_pre


def _header(ns, imports):
    return lean_header().replace(program().card+".WindowFacts", "\npublic import ".join(imports)) + f"""
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export OSWitness.Linux
open CertiFFI.Math.WeierstrassJac EC EC.Secp256k1Table IsaWitness.Std.Translate KitMem IsaWitness.Release.Export.KitMem
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
"""


def _children(plan, plans):
    return [_camel_name(s) for s in chain_children(plan, plans)]


def _site(pc, child, owner="", shared=True):
    """One call. `shared` names the target relative to the base of the field functions."""
    prefix = f"Standalone.{owner}." if owner else ""
    away = f"away.in{owner}" if owner else "away"
    c = _camel_name(child)
    field = c[4:5].lower() + c[5:]
    norm = program().listing('field_base')
    target = f"""atTarget (congrArg (fun b => (fieldPCs b).{field})
        (show Shared.base {c}.listing = Shared.base {norm}.listing by same_base)) <|
      """ if shared and program().is_field(child) else ""
    return f"""
    ({target}blockSite (code.stoppedBl {prefix}bl_{pc} ({away}.here {pc} (by decide))
        ({away}.in{c}.here 0 (by decide)))
      ({away}.in{c}.lookup code 0 (by decide))
      (resumeStop ⟨_,code _ _ {prefix}continuation_{pc}⟩ (by
        have eq : {prefix}pc_{pc} + 4#64 = {prefix}Live.loc {pc+1} := by
          unfold {prefix}pc_{pc} {prefix}Live.loc {prefix}Live.origin
          rw [BitVec.add_assoc]
          rfl
        change {prefix}pc_{pc} + 4#64 ≠ stop
        rw [eq]
        exact {away}.here _ (by decide))))"""


def _point_children(plan, plans):
    direct = {c for _, c in plan.calls if not program().is_field(c)}
    require(direct == {program().role("double"), program().role("move")}, "unexpected point callees")
    double, move = plans[program().role("double")], plans[program().role("move")]
    d, m = map(_camel_name, (double.spec.symbol, move.spec.symbol))
    dr, = double.returns
    mr, = move.returns
    dbl = ",".join(_site(i,c,d) for i,c in double.calls)
    moves = "".join(_site(i,c,m,shared=False) for i,c in move.calls)
    return f"""  have sg := stopAt_safe good stop
  have sd := stopAt_det det stop
  let nested : GejDoubleSites (stopAt E stop) (Shared.base {d}.listing)
      (fieldPCs (Shared.base {program().listing('field_base')}.listing)) := ⟨{dbl}⟩
  have dbl := {double.spec.symbol}_as_callee compat sg sd
    (away.in{d}.code code) (away.in{d}.lookup code {dr} (by decide)) nested
    (fieldCallees good det code fields fermat)
  have move := {move.spec.symbol}_as_callee sg sd
    (away.in{m}.code code) (away.in{m}.lookup code {mr} (by decide)){moves}
    (linkedCmov sg sd (Shared.base {program().listing('replay')}.listing) (away.in{m}.in{program().listing('replay')}.lookup code))
"""


def _second(plan):
    if len(plan.spec.buffers) == 2:
        return "", "", "", ""
    kind = "Ge" if plan.spec.buffers[2].size == 72 else "Gej"
    inputs = f"""
    (other : {kind}MemAt s z.p2 b) (ca : GejCanonical a) (cb : {kind}Canonical b)"""
    return f" {{b : {kind}Val}}", inputs, " b", " other ca cb"


def _budget(plan):
    depth, frame = plan.depth, plan.spec.frame
    size = plan.spec.buffers[0].size
    if len(plan.spec.buffers) == 3:
        mixed = plan.spec.buffers[2].size == 72
        flag = """
    (fun j hj => h.memory.normal _ (h.span2.covers j hj))
    (beq_iff_eq.mpr
      (h.span2.subspan (m := 8) (d := 8) 64 (by decide) rfl (by decide) (by decide)).aligned)""" if mixed else ""
        return f"""  have pre := {"gejAddGeBudget" if mixed else "gejAddBudget"} budget
    (pointWriteStop stop h.span0 h.writeSlice0)
    (h.memory.pointRead h.span1) (h.memory.pointRead h.span2){flag}
    (by rw [bot]; exact h.apart0.flip.disjoint h.span0 h.frame)
    (by rw [bot]; exact h.apart1.flip.disjoint h.span1 h.frame)
    (by rw [bot]; exact h.apart2.flip.disjoint h.span2 h.frame) ret"""
    if size == 72:
        return f"""  have output : AffineOutput (stopAt E stop) s z.p0 := by
    refine ⟨h.memory.pointRead h.span0,?_,writeOKStop.mpr (h.writeSlice0 64 8 (by decide)).toWriteOK,?_⟩
    · intro i hi
      apply writeStop.mpr
      apply fieldWrite (h.span0.subspan (32 * i) (by omega) rfl (by decide) (by omega))
      intro off n fit
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h.writeSlice0 _ _ (by omega)
    · exact beq_iff_eq.mpr
        (h.span0.subspan (m := 8) (d := 8) 64 (by decide) rfl (by decide) (by decide)).aligned
  have pre := affineBudget budget (h.memory.pointRead h.span1) output
    (by rw [bot]; exact h.apart0.flip.disjoint h.span0 h.frame)
    (by rw [bot]; exact h.apart1.flip.disjoint h.span1 h.frame)
    (h.alias0_1.disjoint h.span0 h.span1) ret"""
    off = depth-frame
    return f"""  have own : s.regs.SP_EL0 - {frame}#64 = z.stack + {off}#64 := by
    rw [h.sp]; bv_omega
  have pre := doubleBudget budget (h.memory.pointRead h.span1)
    (pointWriteStop stop h.span0 h.writeSlice0)
    (by
      rw [own]
      exact (h.apart0.suffix (off := {off}) (size := {frame}) h.frame (by decide)).flip.disjoint
        h.span0 (h.frame.subspan {off} (by decide) rfl (d := 16) (by decide) (by decide)))
    (by rw [bot]; exact h.apart1.flip.disjoint h.span1 h.frame) ret"""


def emit_point_caller(plan, plans, rows, source, *, keep=True):
    """Prove the postcondition of the existing point theorem on the recorded return."""
    spec = plan.spec
    name = _camel_name(spec.symbol)
    module, decl = source
    kind = _camel_name(spec.symbol.removeprefix("ct_"))
    binary = len(spec.buffers) == 3
    require(keep and module == "EC."+kind and decl == f"EC.{spec.symbol}_contract"
            and plan.calls and not spec.loops and len(plan.returns) == 1
            and all(rows[pc].tag == "bl" and (binary or program().is_field(c)) for pc,c in plan.calls),
            "expected a point caller")
    size = spec.buffers[0].size
    layout = [(b.reg,b.size,b.mode,b.align) for b in spec.buffers]
    require(size in (72,96) and layout[:2] == [(0,size,"w",8),(1,96,"r",8)]
            and (len(layout) == 2 or (binary and size == 96 and layout[2] in
                 ((2,72,"r",8),(2,96,"r",8)))), "unexpected point buffers")
    binder, inputs, value, _ = _second(plan)
    nested = _point_children(plan, plans) if binary else ""
    entries = ""
    if binary:
        double, move = (_camel_name(program().role(role)) for role in ("double", "move"))
        entries = f"\n      (Standalone.{double}.Live.loc 0) (Standalone.{move}.Live.loc 0)"
    regs = "\n  · rw [gprAt_eq_getElem (by decide)]; exact h.reg2" if binary else ""
    ns = f"{program().card}.Standalone.{name}"
    children = _children(plan, plans)
    targets = "".join(f"\n    (rows{c} : Standalone.{c}.Placed plan)" for c in children)
    args = " ".join("rows"+c for c in children)
    sites = ",".join(_site(pc,c) for pc,c in plan.calls)
    protected = f"(fun q => Untagged q ∧ ¬ InRange z.p0 {size} q ∧ ¬ InStackScratch s.regs.SP_EL0 {plan.depth} q)"
    subst = {"rPtr": "z.p0", "s₀": "s", "P": protected}
    result = re.sub(r"\w+", lambda m: subst.get(m[0],m[0]), spec.post)
    imports = [ns+"Epilogue", program().card+".LoadInner", program().card+".StoppedCalls", program().card+".StoppedField",
               program().function+".CTKernel.EC.AffineBudget", "CertiFFI.Card.Entry.FunctionalAdapter"]
    if binary:
        imports.extend(program().function+".CTKernel.EC."+mod for mod in ("Composition", "AddBudget"))
    return _header(ns, imports) + f"""
abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count,
    plan (Live.loc i) = some ({name}.operands i,8)

abbrev Result [FieldLaw Fp] (z : Args) (s : State) (a : GejVal){binder.replace("{","(").replace("}",")")} :=
  {result}

theorem sameRun {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{s : State}} {{stop : VA}}
    {{B : State → Prop}} {{plan : AccessPlan}} {{a : GejVal}}{binder}
    [FL : FieldLaw Fp] (compat : FpCompat FL) (fermat : FermatP)
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (clear : Live.Clear z.lr) (away : Live.Clear stop) (fields : FieldClear stop)
    (ne : z.lr ≠ stop) (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w)
    (rows : Placed plan){targets}
    (next : Timed 1 E z.lr stop B (fun _ => True))
    (ready : ∀ t, Mapped P t → Sequence.Kept s t → B t)
    (h : Ready E P z s) (input : GejMemAt s z.p1 a){inputs} (start : At E (Live.loc 0) s) :
    ∃ n t, Run E n s t ∧ At E z.lr t ∧ (Mapped P t ∧ Result z s a{value} t) ∧
      Recorded plan E P n s t := by
  have lr : gprAt s 30 = z.lr := (gprAt_eq_getElem (by decide)).trans h.lr
  have ret : ∃ w, (stopAt E stop).code (gprAt s 30) w := by
    rw [lr]
    exact resumeStop cont ne
  have bot : s.regs.SP_EL0 - {plan.depth}#64 = z.stack := by
    rw [h.sp,BitVec.add_sub_cancel]
  have budget : ByteBudget (stopAt E stop) s (s.regs.SP_EL0 - {plan.depth}#64) {plan.depth} := by
    rw [bot]
    exact byteStop stop h.budget
{_budget(plan)}
{nested}  let sites : {kind}Sites (stopAt E stop) (Shared.base {name}.listing)
      (fieldPCs (Shared.base {program().listing('field_base')}.listing)){entries} := ⟨{sites}⟩
  have fn := {decl} compat (stopAt_safe good stop) (stopAt_det det stop)
    (away.code code) (away.lookup code {plan.returns[0]} (by decide)) sites
    (fieldCallees good det code fields fermat){" dbl move" if binary else ""} s z.lr z.p0 z.p1{" z.p2" if binary else ""} a{value}
    {protected}{" ca cb" if binary else ""} (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)
  apply Sequence.consumeKept (s₀ := s) (a := z){" compat fermat" if binary else ""} k good det code clear low cont rows {args}
    (attachContract fn) (away.here 0 (by decide)) ne next ready s start
  refine ⟨h,rfl,rfl,pre,?_,?_,{"?_," if binary else ""}lr,input{",other" if binary else ""}⟩
  · rw [gprAt_eq_getElem (by decide)]; exact h.reg0
  · rw [gprAt_eq_getElem (by decide)]; exact h.reg1{regs}

end {ns}
end
"""


def emit_point_sites(parent, plan, plans, rows, source, *, keep=True):
    """Consume the actual continuation at every incoming branch on one indexed plan."""
    name, c = map(_camel_name, (parent.spec.symbol,plan.spec.symbol))
    ns = f"{program().card}.Standalone.{name}.Incoming.{c}"
    children = [c, *_children(plan, plans)]
    imports = [f"{program().card}.Standalone.{name}To{c}", f"{program().card}.Standalone.{c}Clear",
               "CertiFFI.Card.Walk.Continuation"]
    imports.extend(f"{program().card}.Standalone.{s}Placed" for s in children)
    binder, inputs, value, proofs = _second(plan)
    chain = not binder
    if chain:
        imports.append(f"{program().card}.PointReturn")
    text = _header(ns, imports) + "open CT0Route\n"
    sites = [i for i, child in parent.calls if child == plan.spec.symbol]
    require(keep and sites and source[1] == f"EC.{plan.spec.symbol}_contract",
            "missing retained incoming call")
    placements = " ".join(f"(Standalone.{n}.placedIndexed hc)" for n in children)
    for pc in sites:
        require(pc+2 < len(rows) and rows[pc].tag == "bl", "missing continuation")
        row = rows[pc+1]
        extra, look, ready = emit_lookahead(row, depth=plan.depth, parent=parent, rows=rows, pc=pc)
        pre = lookahead_pre(row)
        for label, addr in (("clear", f"pc_{pc} + 4#64"), ("away", f"pc_{pc} + 4#64 + 4#64")):
            text += f"""
private theorem {label}_{pc} : Standalone.{c}.Live.Clear ({addr}) := by
  exact Standalone.{c}.Live.clearAt _ (by decide +kernel)
"""
        text += f"""
private theorem fields_{pc} : FieldClear (pc_{pc} + 4#64 + 4#64) :=
  fieldClearAt _ (by decide +kernel)

theorem site_{pc} {{E : Env}} {{P : VA → Prop}} {{ctx : Context}} {{s : State}}
    {{z : Standalone.{c}.Args}} {{a : GejVal}}{binder} (hc : ctx.base = Shared.base)
    [FL : FieldLaw Fp] (compat : FpCompat FL) (fermat : FermatP)
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (lr : z.lr = pc_{pc} + 4#64) (h : Standalone.{c}.Ready E P z s){extra}
    (input : GejMemAt s z.p1 a){inputs} (start : At E (Standalone.{c}.Live.loc 0) s) :
    ∃ n t, Run E n s t ∧ At E z.lr t ∧ (Mapped P t ∧ Standalone.{c}.Result z s a{value} t) ∧
      Recorded (Indexed.access ctx) E P n s t := by
  have mem := code _ _ continuation_{pc}
  have post : E.code (pc_{pc} + 4#64 + 4#64) ({name}.words {pc+2}) := by
    unfold pc_{pc}
    rw [BitVec.add_assoc,BitVec.add_assoc]
    exact code _ _ (Standalone.{name}.textCode {pc+2} (by decide))
{look}
  exact Standalone.{c}.sameRun (B := {pre}) compat fermat k good det code
    (by rw [lr]; exact clear_{pc}) away_{pc} fields_{pc}
    (by rw [lr]; by_distance) (by rw [lr]; by_distance) (by rw [lr]; exact ⟨_,mem⟩)
    {placements}
    (by rw [lr]; exact look) {ready} h input{proofs} start
"""
        if chain:
            text += emit_point_return(name, pc, plan, children, extra, look, pre, ready,
                                      move=False)
    return text + f"end {ns}\nend\n"
