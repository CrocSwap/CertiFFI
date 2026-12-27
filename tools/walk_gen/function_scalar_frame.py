# SPDX-License-Identifier: Apache-2.0
"""Join a unary scalar frame with a recorded sequence of binary and counted calls."""
from .program import program
from .function_entry import _camel_name, require
from .function_epilogue import _clear_paths
from .function_scalar_count import frame_separation
from .function_scalar_leaf import OUTPUT, limb_prelude
from .function_spills import access


def emit_framed_scalar(plan, plans, rows, source):
    spec = plan.spec
    name = _camel_name(spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    module, decl = source
    require(module == f"Scalar.{name}" and decl == f"{module}.{spec.symbol}_contract",
            "expected a unary scalar contract from the adapter inventory")
    require([(b.reg,b.mode,b.size,b.align,b.active) for b in spec.buffers] ==
            [(0,"w",32,8,"True"),(1,"r",32,8,"True")] and not spec.scalars and not spec.loops,
            "expected one scalar input and output")
    children = _clear_paths(plan, plans)
    direct = {c for _,c in plan.calls}
    require(len(children) == len(direct) == 2, "expected direct binary and counted children")
    leaf, counted = sorted(direct, key=lambda s: len(plans[s].calls))
    require(not plans[leaf].calls and [c for _,c in plans[counted].calls] == [leaf],
            "expected the counted child to call the binary leaf")
    mul, sq = map(_camel_name, (leaf, counted))
    end, = plan.returns
    depth = plan.depth
    saves = [access(r) for r in rows[:plan.calls[0][0]] if r.tag == "strU"]
    require(len(saves) == 1 and saves[0][0] == 31 and rows[end].tag == "ret",
            "expected one stack word spill and final RET")
    off = depth - spec.frame + saves[0][1]
    require(0 <= off and off + 8 <= depth, "spill outside budget")
    imports = [ns+"Epilogue", f"{program().card}.RecordedReturn", f"{program().card}.StoppedPlacement",
               f"{program().kernel}.ECDSA.VerifyInverse", f"{program().kernel}.{module}",
               "CertiFFI.Card.Entry.Consume", "CertiFFI.Card.Entry.ReachedAccess"]
    text, pre, post = limb_prelude(spec, ns, imports, ["a"])
    # A local Result shadows the functional namespace while it is being defined.
    post = post.replace(f"{name}.Result ", f"{module}.Result ", 1)
    sites = "".join(f"\n    (rows{c} : Standalone.{c}.Placed plan)" for c in children)
    retained = "".join(
        f"\n    (fun i hi => (omitPC_away plan ((Live.childClear_{c} {end} (by decide)).here i hi)).trans (rows{c} i hi))"
        for c in children)
    return text + f"""
def Input (E : Env) (z : Args) (s₀ : State) (a : Limbs4) : Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s₀)
  ({pre}) s₀

def Result (z : Args) (s₀ : State) (a : Limbs4) : State → Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let V := el0ReadByte? (seeReset s₀)
  {post}

{frame_separation(depth)}open ECDSA.Inner.V ECDSA.Linked in
theorem functionalCode {{lr : VA}} (good : E.Safe) (det : OpStep.CodeDet E.code)
    (code : LinkedCode E) (clear : Live.Clear lr) :
    Scalar.{name}.Code (stopAt E lr) (base {name}.listing) (base {mul}.listing) (base {sq}.listing) := by
  have symbols : InverseSymbols (stopAt E lr) (base {name}.listing - scalarUnit) := by
    constructor <;> unfold ECDSA.Linked.mapped <;> rw [BitVec.sub_add_cancel]
    · exact clear.lookup code
    · rw [show base {name}.listing = base {sq}.listing by by_address]
      exact clear.in{sq}.lookup code
    · rw [show base {name}.listing = base {mul}.listing by by_address]
      exact clear.in{mul}.lookup code
  rw [show base {mul}.listing = base {name}.listing by by_address,
      show base {sq}.listing = base {name}.listing by by_address]
  simpa only [BitVec.sub_add_cancel] using
    inverseCodeOfSymbols (stopAt_safe good lr) (stopAt_det det lr) symbols

abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count, plan (Live.loc i) = some ({name}.operands i,8)

theorem liveReturn {{u : State}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w) (rows : Placed plan){sites}
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ a m v t, Input E z s₀ a ∧ Run E m s₀ v ∧ At E (Live.loc {end}) v ∧
      Result z s₀ a v ∧ Run E 1 v t ∧ At E z.lr t ∧
      Returns E P z.p0 z.stack {depth} u t ∧ Recorded plan E P (m+1) s₀ t := by
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let V := el0ReadByte? (seeReset s₀)
  have initial : atState s₀ g sp none V s₀ := ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
  obtain ⟨a,ra⟩ := readPair h.memory h.span1
{OUTPUT}  have pr : Sequence.Placed (omitPC plan (Live.loc {end})) := by
    intro i hi
    have ne := (by by_distance : ∀ j : Fin {end}, Live.loc j.val ≠ Live.loc {end}) ⟨i,hi⟩
    exact (omitPC_away plan ne).trans (rows i (Nat.lt_trans hi (by decide)))
  obtain ⟨m,walk⟩ := Sequence.body k good det code pr{retained}
    s₀ start h
  have bot : sp + (-{depth}#64) = z.stack := by unfold sp; rw [h.sp]; bv_omega
  have body := {decl} (functionalCode good det code clear) g sp none V a
    (s := s₀) (by rw [bot]; exact stackStop.mpr h.budget.toStackBudget)
    (by rw [show sp + (-{depth-off}#64) = z.stack + {off}#64 by unfold sp; rw [h.sp]; bv_omega]
        exact ((h.budget.write {off} 8 (by decide)).stopped z.lr).toWriteOK)
    (by rw [show g[1] = z.p1 from h.reg1]; exact ra)
    (by rw [show g[0] = z.p0 from h.reg0]; exact ⟨dst.lo.stopped _,dst.al,dst.hi.stopped _,dst.ah⟩)
    (by rw [bot,show g[1] = z.p1 from h.reg1]; exact awayData h.apart1 h.frame.low h.span1.low)
    (by rw [bot,show g[0] = z.p0 from h.reg0]; exact awayData h.apart0 h.frame.low h.span0.low)
  have site : RetSite E (Live.loc {end}) z.lr := ⟨Live.lookup code {end} (by decide),cont,low⟩
  have row : plan (Live.loc {end}) = some (.ret retX30Fields,8) := rows {end} (by decide)
  obtain ⟨v,t,run,cur,value,last,out,ret,log⟩ :=
    fieldReturnAt (d := z.p0) (p := z.stack) (n := {depth}) k good det site
      (clear.here 0 (by decide)) (clear.here {end} (by decide)) row bl start walk body initial
      (by rintro v ⟨_,_,_,_,q⟩; exact q.2.2.1) (by
        rintro v ⟨_,_,saved,_,q⟩ i hi ge
        rw [q.2.1]
        exact saved i hi ge) (by
        rintro v ⟨_,_,_,stable,q⟩ x lowX away stk
        rw [← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset v,q.2.2.2.2 x lowX]
        unfold Scalar.CtScMul.patchLimbs4
        rw [show g[0] = z.p0 from h.reg0]
        rw [untouched (disj_sub_window (off := 16) (subSize := 16) (by decide) away)]
        rw [untouched (p := z.p0) (n := 16) (q := x)
          (by simpa using disj_sub_window (off := 0) (subSize := 16) (by decide) away)]
        rw [stable x (by rw [bot]; exact awayByte stk)]
        unfold V
        rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset])
  exact ⟨a,m,v,t,⟨h.reg0,dst,h.reg1,ra,initial⟩,run,cur,value,last,out,ret,log⟩

end {ns}
end
"""
