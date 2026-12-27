/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitBranchRunDefs
public import CertiFFI.Card.Rules.Release.Export.SvebRetArm

/-!
# `Release.Export.KitBranchRun`: direct-branch programs under an invariant kept by profiling

Card-kit lane L2 (Doug D1999), program level. For the four direct branches a straight-line card
does not cover (`B`, `BL`, `B.cond`, `CBZ`/`CBNZ`), each program runs to an ok state from any
state, given an invariant `K` that holds after the program's own register writes and is kept by
every profiling call. The final registers are `retWrite` (`PC := address`, `__BranchTaken :=
true`) of a `K` state when the branch is taken, and a `K` state's registers when it is not. As in
`SvebRetArm.ret_prog_run_K`, there is no claim that profiling keeps every register.

* `profileTarget_run_K`, `branchProg_run_K`: the shared taken tail.
* `notTaken_run_K`: the shared not-taken tail (an SPE draw and a profiling call).
* `b_prog_run_K`, `bl_link_run_K`, `cond_prog_run_K`, `compare_prog_run_K`: the form programs.
-/

open IsaWitness.Release.Export.SvebM1b (run_bump run_choose run_peek run_setRegs run_skip run_test)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitBranch
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export.SvebM1b (run_call retWrite)
open IsaWitness.Release.Export.SvebM1b (run_bump run_skip run_peek run_setRegs run_test run_choose)
set_option autoImplicit false

/-- The taken tail's profiling and target write. -/
theorem profileTarget_run_K (target address : BitVec 64) (kind : BranchType) (cond : Bool)
    (s : State) (K : State → Prop) (hs : K s) (hprof : ProfKeeps K) :
    ∃ t, (Impl.Forms.Branch.profileTarget target address kind cond).run s = .ok () t ∧
      ∃ u, K u ∧ t.regs = retWrite address u.regs ∧ t.mem = u.mem := by
  have fin : ∀ u : State, K u → ∃ t, (Impl.Forms.Branch.writeTarget address).run u = .ok () t ∧
      ∃ u', K u' ∧ t.regs = retWrite address u'.regs ∧ t.mem = u'.mem := by
    intro u ku
    unfold Impl.Forms.Branch.writeTarget
    rw [run_setRegs]
    exact ⟨_, rfl, u, ku, rfl, rfl⟩
  have nxt : ∀ u : State, K u → ∃ t,
      (Impl.SimdAccess.testRegs (fun r => featureAt r .FEAT_SPE)
        (.call (fun _ => .profile (.speBranch target kind cond true))
          (fun _ => Impl.Forms.Branch.writeTarget address))
        (Impl.Forms.Branch.writeTarget address)).run u = .ok () t ∧
      ∃ u', K u' ∧ t.regs = retWrite address u'.regs ∧ t.mem = u'.mem := by
    intro u ku
    unfold Impl.SimdAccess.testRegs
    rw [run_test]
    split
    · obtain ⟨t1, ht1, kt1⟩ := hprof u _ ku
      rw [run_call _ _ _ () t1 ht1]
      exact fin t1 kt1
    · exact fin u ku
  unfold Impl.Forms.Branch.profileTarget
  simp only
  unfold Impl.SimdAccess.testRegs
  rw [run_test]
  split
  · obtain ⟨t1, ht1, kt1⟩ := hprof s _ hs
    rw [run_call _ _ _ () t1 ht1]
    exact nxt t1 kt1
  · exact nxt s hs

/-- **The taken tail.** `branchProg` records the branch type, skips the address sites, and
writes the normalized target (computed after the type write). -/
theorem branchProg_run_K (target : BitVec 64) (kind : BranchType) (cond : Bool) (s : State)
    (K : State → Prop)
    (hK : ∀ st : State, st.regs = Register.Branchtypetaken.set kind s.regs → st.mem = s.mem →
      K st)
    (hprof : ProfKeeps K) :
    ∃ t, (Impl.Forms.Branch.branchProg target kind cond).run s = .ok () t ∧
      ∃ u, K u ∧ t.regs = retWrite (Impl.Forms.Branch.normalizedAddress
          (Register.Branchtypetaken.set kind s.regs) target) u.regs ∧ t.mem = u.mem := by
  unfold Impl.Forms.Branch.branchProg
  rw [run_setRegs]
  obtain ⟨s3, h3, r3, m3⟩ := run_skip Impl.Forms.Branch.addressSites
    { s with regs := Register.Branchtypetaken.set kind s.regs }
  rw [h3 _, run_peek, r3]
  exact profileTarget_run_K _ _ _ _ s3 K (hK s3 r3 m3) hprof

/-- **The not-taken tail.** An SPE draw and (with SPE) one profiling call; no register write. -/
theorem notTaken_run_K (s : State) (K : State → Prop)
    (hK : ∀ st : State, st.regs = s.regs → st.mem = s.mem → K st) (hprof : ProfKeeps K) :
    ∃ t, Impl.Forms.Branch.Cond.notTaken.run s = .ok () t ∧ K t := by
  unfold Impl.Forms.Branch.Cond.notTaken Impl.SimdAccess.testRegs
  rw [run_test]
  split
  · obtain ⟨v, s1, h1, r1, m1⟩ := run_choose 6 (Undef.bits 64) (Impl.undef_pure _ trivial) s
    rw [h1 _]
    obtain ⟨t1, ht1, kt1⟩ := hprof s1 _ (hK s1 r1 m1)
    rw [run_call _ _ _ () t1 ht1]
    exact ⟨t1, rfl, kt1⟩
  · exact ⟨s, rfl, hK s rfl rfl⟩

/-- **`B imm26`.** -/
theorem b_prog_run_K (imm : BitVec 26) (s : State) (K : State → Prop)
    (hK : ∀ st : State, st.regs = Register.Branchtypetaken.set .BranchType_DIR s.regs →
      st.mem = s.mem → K st)
    (hprof : ProfKeeps K) :
    ∃ t, (Impl.Forms.Branch.B.program imm).run s = .ok () t ∧
      ∃ u, K u ∧ t.regs = retWrite (Impl.Forms.Branch.normalizedAddress
          (Register.Branchtypetaken.set .BranchType_DIR s.regs)
          (Impl.Forms.Branch.B.target imm s.regs)) u.regs ∧ t.mem = u.mem := by
  unfold Impl.Forms.Branch.B.program
  rw [run_peek]
  exact branchProg_run_K _ _ _ s K hK hprof

/-- **`BL imm26`, link and branch** (the program after the control-stack test, with the stack
push off): X30 := PC + 4, then the taken tail. -/
theorem bl_link_run_K (imm : BitVec 26) (s : State) (K : State → Prop)
    (hK : ∀ st : State, st.regs = Register.Branchtypetaken.set .BranchType_DIRCALL
        (Register.R30.set (Impl.Forms.Branch.BL.returnAddress s.regs) s.regs) →
      st.mem = s.mem → K st)
    (hprof : ProfKeeps K) :
    ∃ t, (Impl.Forms.Branch.BL.linkAndBranch imm).run s = .ok () t ∧
      ∃ u, K u ∧ t.regs = retWrite (Impl.Forms.Branch.normalizedAddress
          (Register.Branchtypetaken.set .BranchType_DIRCALL
            (Register.R30.set (Impl.Forms.Branch.BL.returnAddress s.regs) s.regs))
          (Impl.Forms.Branch.BL.target imm s.regs)) u.regs ∧ t.mem = u.mem := by
  unfold Impl.Forms.Branch.BL.linkAndBranch
  rw [run_peek, run_setRegs, run_peek]
  exact branchProg_run_K _ _ _ _ K hK hprof

/-- **`BL imm26`** with the control-stack push off. -/
theorem bl_prog_run_K (imm : BitVec 26) (s : State)
    (hgcs : Impl.Forms.Branch.gcsPushAt s.regs = false) (K : State → Prop)
    (hK : ∀ st : State, st.regs = Register.Branchtypetaken.set .BranchType_DIRCALL
        (Register.R30.set (Impl.Forms.Branch.BL.returnAddress s.regs) s.regs) →
      st.mem = s.mem → K st)
    (hprof : ProfKeeps K) :
    ∃ t, (Impl.Forms.Branch.BL.program imm).run s = .ok () t ∧
      ∃ u, K u ∧ t.regs = retWrite (Impl.Forms.Branch.normalizedAddress
          (Register.Branchtypetaken.set .BranchType_DIRCALL
            (Register.R30.set (Impl.Forms.Branch.BL.returnAddress s.regs) s.regs))
          (Impl.Forms.Branch.BL.target imm s.regs)) u.regs ∧ t.mem = u.mem := by
  unfold Impl.Forms.Branch.BL.program
  obtain ⟨s2, h2, r2, m2⟩ := run_skip Impl.Forms.Branch.gcsPushSites s
  rw [h2 _]
  unfold Impl.SimdAccess.testRegs
  rw [run_test]
  have hg : Impl.Forms.Branch.gcsPushAt s2.regs = false := by rw [r2]; exact hgcs
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  have e := bl_link_run_K imm s2 K (fun st h1 h3 => hK st (by rw [h1, r2]) (h3.trans m2)) hprof
  rw [r2] at e
  exact e

/-- **`B.cond`**: taken iff `cond` holds of PSTATE. -/
theorem cond_prog_run_K (cond : BitVec 4) (imm : BitVec 19) (s : State) (K : State → Prop)
    (hK0 : ∀ st : State, st.regs = s.regs → st.mem = s.mem → K st)
    (hK : ∀ st : State, st.regs = Register.Branchtypetaken.set .BranchType_DIR s.regs →
      st.mem = s.mem → K st)
    (hprof : ProfKeeps K) :
    ∃ t, (Impl.Forms.Branch.Cond.program cond imm).run s = .ok () t ∧ ∃ u, K u ∧ t.mem = u.mem ∧
      (Impl.Forms.Conditional.holds cond s.regs.PSTATE = true →
        t.regs = retWrite (Impl.Forms.Branch.normalizedAddress
          (Register.Branchtypetaken.set .BranchType_DIR s.regs)
          (Impl.Forms.Branch.Cond.target imm s.regs)) u.regs) ∧
      (Impl.Forms.Conditional.holds cond s.regs.PSTATE = false → t.regs = u.regs) := by
  unfold Impl.Forms.Branch.Cond.program
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 669 s
  rw [h1 _]
  unfold Impl.SimdAccess.testRegs
  rw [run_test]
  simp only [r1]
  split
  · rename_i hc
    rw [run_peek]
    obtain ⟨t, ht, u, ku, et, mt⟩ := branchProg_run_K (Impl.Forms.Branch.Cond.target imm s1.regs)
      .BranchType_DIR true s1 K (fun st h3 h4 => hK st (by rw [h3, r1]) (h4.trans m1)) hprof
    rw [r1] at et
    refine ⟨t, ht, u, ku, mt, fun _ => et, fun hf => ?_⟩
    rw [hf] at hc; cases hc
  · rename_i hc
    obtain ⟨t, ht, kt⟩ := notTaken_run_K s1 K
      (fun st h3 h4 => hK0 st (by rw [h3, r1]) (h4.trans m1)) hprof
    refine ⟨t, ht, t, kt, rfl, fun ht' => absurd ht' hc, fun _ => rfl⟩

/-- **`CBZ`/`CBNZ`**: taken iff the operand's zero test equals `iszero`. -/
theorem compare_prog_run_K (iszero : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19)
    (s : State) (K : State → Prop)
    (hK0 : ∀ st : State, st.regs = s.regs → st.mem = s.mem → K st)
    (hK : ∀ st : State, st.regs = Register.Branchtypetaken.set .BranchType_DIR s.regs →
      st.mem = s.mem → K st)
    (hprof : ProfKeeps K) :
    ∃ t, (Impl.Forms.Branch.Compare.program iszero sf rt imm).run s = .ok () t ∧
      ∃ u, K u ∧ t.mem = u.mem ∧
      ((IsZero (Impl.Forms.Branch.Compare.operand sf rt.toNat s.regs) == iszero) = true →
        t.regs = retWrite (Impl.Forms.Branch.normalizedAddress
          (Register.Branchtypetaken.set .BranchType_DIR s.regs)
          (Impl.Forms.Branch.Compare.target imm s.regs)) u.regs) ∧
      ((IsZero (Impl.Forms.Branch.Compare.operand sf rt.toNat s.regs) == iszero) = false →
        t.regs = u.regs) := by
  unfold Impl.Forms.Branch.Compare.program Impl.SimdAccess.testRegs
  rw [run_test]
  split
  · rename_i hc
    rw [run_peek]
    obtain ⟨t, ht, u, ku, et, mt⟩ := branchProg_run_K (Impl.Forms.Branch.Compare.target imm s.regs)
      .BranchType_DIR true s K hK hprof
    refine ⟨t, ht, u, ku, mt, fun _ => et, fun hf => ?_⟩
    simp only [hf] at hc; cases hc
  · rename_i hc
    obtain ⟨t, ht, kt⟩ := notTaken_run_K s K hK0 hprof
    exact ⟨t, ht, t, kt, rfl, fun ht' => absurd ht' (by simpa using hc), fun _ => rfl⟩

end CertiFFI.Card.Rules.Release.Export.KitBranch
