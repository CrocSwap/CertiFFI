/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebLdp

/-!
# `Release.Export.SvebRet`: `ret`, run (Doug D1746; M1b B1c)

`ret Xn` with the guarded control stack off for the access (`gcsPushAt = false`): the program reads
`X[n]`, clears `BTypeNext`, records the branch type, makes the optional BRBE/SPE profile calls
(hypothesis `hprof`: they return keeping registers and memory) and writes `PC := address`,
`__BranchTaken := true`, where `address = normalizedAddress r X[n]`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
set_option autoImplicit false

/-- The registers after `ret`'s branch-type writes, before the profile calls. -/
def retRegs (r : Regs) : Regs :=
  Register.Branchtypetaken.set .BranchType_RET (Register.BTypeNext.set 0#2 r)

/-- The registers after `ret`, from the start registers `r`. -/
def retFinal (Rn : BitVec 5) (r : Regs) : Regs :=
  { retRegs r with
    _PC := IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress (retRegs r)
      (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat r),
    __BranchTaken := true }

theorem ret_prog_run (Rn : BitVec 5) (s : State)
    (hgcs : IsaWitness.Forms.Impl.Forms.Branch.gcsPushAt s.regs = false)
    (hprof : ∀ (st : State) (op : ProfOp), st.regs = retRegs s.regs → st.mem = s.mem →
      ∃ t, (Call.profile op).run st = .ok () t ∧ t.regs = st.regs ∧ t.mem = st.mem) :
    ∃ t, (IsaWitness.Forms.Impl.Forms.Branch.Return.program Rn).run s = .ok () t ∧
      t.regs = retFinal Rn s.regs ∧ t.mem = s.mem := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4004 s
  unfold IsaWitness.Forms.Impl.Forms.Branch.Return.program
  rw [h1 _, run_peek]
  unfold IsaWitness.Forms.Impl.Forms.Branch.Return.targetCheck
  obtain ⟨s2, h2, r2, m2⟩ := run_skip IsaWitness.Forms.Impl.Forms.Branch.gcsPushSites s1
  rw [h2 _]
  unfold IsaWitness.Forms.Impl.SimdAccess.testRegs
  rw [run_test]
  have hg : IsaWitness.Forms.Impl.Forms.Branch.gcsPushAt s2.regs = false := by rw [r2, r1]; exact
      hgcs
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  unfold IsaWitness.Forms.Impl.Forms.Branch.Return.tail
  rw [run_setRegs]
  unfold IsaWitness.Forms.Impl.Forms.Branch.branchProg
  rw [run_setRegs]
  obtain ⟨s3, h3, r3, m3⟩ := run_skip IsaWitness.Forms.Impl.Forms.Branch.addressSites
    { { s2 with regs := Register.BTypeNext.set 0#2 s2.regs } with
      regs := Register.Branchtypetaken.set .BranchType_RET
        (Register.BTypeNext.set 0#2 s2.regs) }
  rw [h3 _, run_peek]
  have e3 : s3.regs = retRegs s.regs := by rw [r3, ← r1, ← r2]; rfl
  have f3 : s3.mem = s.mem := by rw [m3, m2, m1]
  have tg : IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s1.regs =
      IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s.regs := by rw [r1]
  rw [tg, e3]
  have fin : ∀ u : State, u.regs = retRegs s.regs → u.mem = s.mem → ∃ t,
      (IsaWitness.Forms.Impl.Forms.Branch.writeTarget
          (IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress (retRegs s.regs)
        (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s.regs))).run u = .ok () t ∧
      t.regs = retFinal Rn s.regs ∧ t.mem = s.mem := by
    intro u eu fu
    unfold IsaWitness.Forms.Impl.Forms.Branch.writeTarget
    rw [run_setRegs]
    refine ⟨_, rfl, ?_, fu⟩
    simp only [eu]
    rfl
  have nxt : ∀ u : State, u.regs = retRegs s.regs → u.mem = s.mem → ∃ t,
      (IsaWitness.Forms.Impl.SimdAccess.testRegs (fun r => featureAt r .FEAT_SPE)
        (.call (fun _ => .profile (.speBranch (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue
            Rn.toNat s.regs)
          .BranchType_RET false true)) (fun _ => IsaWitness.Forms.Impl.Forms.Branch.writeTarget
            (IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress (retRegs s.regs)
              (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s.regs))))
        (IsaWitness.Forms.Impl.Forms.Branch.writeTarget
            (IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress (retRegs s.regs)
          (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat s.regs)))).run u = .ok () t
              ∧
      t.regs = retFinal Rn s.regs ∧ t.mem = s.mem := by
    intro u eu fu
    unfold IsaWitness.Forms.Impl.SimdAccess.testRegs
    rw [run_test]
    split
    · obtain ⟨t1, ht1, et1, ft1⟩ := hprof u _ eu fu
      rw [run_call _ _ _ () t1 ht1]
      exact fin t1 (et1.trans eu) (ft1.trans fu)
    · exact fin u eu fu
  unfold IsaWitness.Forms.Impl.Forms.Branch.profileTarget
  simp only
  unfold IsaWitness.Forms.Impl.SimdAccess.testRegs
  rw [run_test]
  split
  · obtain ⟨t1, ht1, et1, ft1⟩ := hprof s3 _ e3 f3
    rw [run_call _ _ _ () t1 ht1]
    exact nxt t1 (et1.trans e3) (ft1.trans f3)
  · exact nxt s3 e3 f3

end CertiFFI.Card.Rules.Release.Export.SvebM1b
