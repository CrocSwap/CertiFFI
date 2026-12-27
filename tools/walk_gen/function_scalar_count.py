# SPDX-License-Identifier: Apache-2.0
"""Link a counted unary scalar contract to the exact timed binary leaf."""
from .program import program
from .encodings import require
from .function_entry import _camel_name
from .function_scalar_leaf import OUTPUT, limb_prelude


def frame_separation(depth):
    return f"""private theorem awayData {{p q : VA}} (ap : Apart p {depth} q 32)
    (low : p.toNat + {depth} ≤ 2^55) (hi : q.toNat + 32 ≤ 2^55) :
    Scalar.CtScMul.Disjoint64 p {depth} q 32 := by
  intro i fit
  unfold Apart at ap
  rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem awayByte {{p q : VA}} (away : ¬ InFoot p {depth} q) :
    Scalar.CtScMul.Disjoint64 p {depth} q 1 := by
  intro j hj
  obtain rfl : j = 0 := by omega
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  suffices ¬ (q-p).toNat < {depth} by omega
  intro bad
  apply away
  refine ⟨(q-p).toNat,by omega,?_⟩
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,show p + (q-p) = q by bv_omega]
  <;> rfl

"""


def emit_counted_scalar(plan, rows, source):
    spec = plan.spec
    name = _camel_name(spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    module, decl = source
    require(module == f"Scalar.{name}" and decl == f"{module}.{spec.symbol}_contract",
            "expected a unary scalar contract from the adapter inventory")
    require([(b.reg,b.mode,b.size,b.align,b.active) for b in spec.buffers] ==
            [(0,"w",32,8,"True"),(1,"r",32,8,"True")] and
            [(x.name,x.reg,x.bits) for x in spec.scalars] == [("n",2,32)],
            "unsupported counted scalar operands")
    (pc,child), = plan.calls
    c = _camel_name(child)
    end, = plan.returns
    depth = plan.depth
    require(rows[pc].tag == "bl" and rows[end].tag == "ret", "expected BL and RET")
    imm, = rows[pc].fields
    imports = [ns+"Counted", f"{program().card}.Standalone.{c}Scalar", f"{program().card}.RecordedReturn",
               f"{program().kernel}.Scalar.InvFrame", f"{program().kernel}.{module}",
               "CertiFFI.Card.Entry.Consume", "CertiFFI.Card.Entry.ReachedAccess"]
    text, pre, post = limb_prelude(spec, ns, imports, ["a"])
    return text + f"""
def Input (E : Env) (z : Args) (s₀ : State) (a : Limbs4) : Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let n := z.x2.toNat
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s₀)
  ({pre}) s₀

def Result (z : Args) (s₀ : State) (a : Limbs4) : State → Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let n := z.x2.toNat
  let V := el0ReadByte? (seeReset s₀)
  {post}

{frame_separation(depth)}theorem liveReturn {{u : State}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w) (rows : Placed plan)
    (target : Standalone.{c}.Placed plan)
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ a v t, Input E z s₀ a ∧ Run E (bodyCost z) s₀ v ∧ At E (Live.loc {end}) v ∧
      Result z s₀ a v ∧ Run E 1 v t ∧ At E z.lr t ∧
      Returns E P z.p0 z.stack {depth} u t ∧ Recorded plan E P (bodyCost z+1) s₀ t := by
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let V := el0ReadByte? (seeReset s₀)
  have initial : atState s₀ g sp none V s₀ := ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
  obtain ⟨a,ra⟩ := readPair h.memory h.span1
{OUTPUT}  have pr : ∀ i < {end}, omitPC plan (Live.loc {end}) (Live.loc i) = some ({name}.operands i,8) := by
    intro i hi
    have ne := (by by_distance : ∀ j : Fin {end}, Live.loc j.val ≠ Live.loc {end}) ⟨i,hi⟩
    exact (omitPC_away plan ne).trans (rows i (Nat.lt_trans hi (by decide)))
  have childRows : Standalone.{c}.Placed (omitPC plan (Live.loc {end})) := by
    intro i hi
    exact (omitPC_away plan ((Live.childClear_{c} {end} (by decide)).here i hi)).trans (target i hi)
  have walk := counted good det code h pr (by
    intro x y ready jump atY
    have resume : pc_{pc} + 4#64 = Live.loc {pc+1} := by
      unfold pc_{pc} Live.loc Live.origin
      rw [BitVec.add_assoc]
      rfl
    have ok : Standalone.{c}.Live.Clear (pc_{pc} + 4#64) := by
      rw [resume]
      exact Live.childClear_{c} _ (by decide)
    obtain ⟨_,_,b,t,_,r,_,_,last,out,ret,log⟩ :=
      Standalone.{c}.liveReturn k good det code ready ok
        (show (pc_{pc} + 4#64).toNat < 2^55 by by_address)
        ⟨_,code _ _ continuation_{pc}⟩ childRows jump atY
    exact ⟨t,r.append last,out,ret,log⟩) start
  have bot : sp + (-{depth}#64) = z.stack := by unfold sp; rw [h.sp]; bv_omega
  have arg : g[2].extractLsb' 0 32 = BitVec.ofNat 32 z.x2.toNat := by
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact h.scalar2
  obtain ⟨g',fl',U,saved,stable,body⟩ := {decl} (stopAt E z.lr)
    (stopAt_safe good _) (stopAt_det det _) s₀ (base {name}.listing) (base {c}.listing)
    {imm}#26 (clear.code code) (clear.in{c}.code code)
    (code.stoppedBl bl_{pc} (clear.here {pc} (by decide)) (clear.in{c}.here 0 (by decide)))
    (by by_address) (by by_address) (by by_address)
    g sp none V z.p0 z.p1 z.x2.toNat z.x2.isLt a h.reg0 h.reg1 arg
    (by apply Scalar.{name}.SqrNStackOK.ofBudget; rw [bot]; exact stackStop.mpr h.budget.toStackBudget)
    (by rw [bot]; exact awayData h.apart1 h.frame.low h.span1.low)
    (by rw [bot]; exact awayData h.apart0 h.frame.low h.span0.low)
    ra.lo ra.hi (dst.lo.stopped z.lr) dst.al (dst.hi.stopped z.lr) dst.ah
  have site : RetSite E (Live.loc {end}) z.lr := ⟨Live.lookup code {end} (by decide),cont,low⟩
  have row : plan (Live.loc {end}) = some (.ret retX30Fields,8) := rows {end} (by decide)
  obtain ⟨v,t,run,cur,value,last,out,ret,log⟩ :=
    fieldReturnAt (d := z.p0) (p := z.stack) (n := {depth}) k good det site
      (clear.here 0 (by decide)) (clear.here {end} (by decide)) row bl start walk body initial
      (fun _ q => q.2.2.1) (by
        intro v q i hi ge
        rw [q.2.1]
        exact saved i hi ge) (by
        intro v q x lowX away stk
        rw [← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset v,q.2.2.2.2 x lowX]
        unfold Scalar.CtScMul.patchLimbs4
        rw [untouched (disj_sub_window (off := 16) (subSize := 16) (by decide) away)]
        rw [untouched (p := z.p0) (n := 16) (q := x)
          (by simpa using disj_sub_window (off := 0) (subSize := 16) (by decide) away)]
        rw [stable x (by rw [bot]; exact awayByte stk)]
        unfold V
        rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset])
  refine ⟨a,v,t,⟨h.reg0,dst,h.reg1,ra,z.x2.isLt,arg,initial⟩,run,cur,
    ⟨g',fl',⟨value.2.2.1,?_⟩,U,by simpa only [BitVec.add_neg_eq_sub] using stable,value⟩,last,out,ret,log⟩
  intro i hi ge
  rw [value.2.1]
  exact saved i hi ge

theorem internalReturn {{u : State}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w) (rows : Placed plan)
    (target : Standalone.{c}.Placed plan)
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ t, Run E (bodyCost z+1) s₀ t ∧ At E z.lr t ∧ Returns E P z.p0 z.stack {depth} u t ∧
      Recorded plan E P (bodyCost z+1) s₀ t := by
  obtain ⟨_,_,t,_,r,_,_,last,out,ret,log⟩ :=
    liveReturn k good det code h clear low cont rows target bl start
  exact ⟨t,r.append last,out,ret,log⟩

end {ns}
end
"""
