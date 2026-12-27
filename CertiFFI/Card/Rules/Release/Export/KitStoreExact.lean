/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitStpExact
public import CertiFFI.Card.Rules.Release.Export.KitStoreU

/-! Exact occurrence counters and state at an unsigned-offset scalar store. -/
open IsaWitness.Release.Export.SvebM1b (run_peek run_setRegs run_test)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitStoreExact
open IsaWitness.Std.TwoRun IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitStore
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

def drawn (s : State) (D : AccessDescriptor) : Prop :=
  let u := bumpState 4464 (bumpState 4463 s)
  ∀ k : ModelGen.AccessDescriptor.ty → Prog,
    (Prog.choose 769 (Undef.model ModelGen.AccessDescriptor) k).run u =
      (k D).run (bumpState 769 u)

theorem paired {s t : State} (cs : s.choiceState = t.choiceState)
    (oc : s.choiceOcc = t.choiceOcc) : ∃ D, drawn s D ∧ drawn t D := by
  unfold drawn
  apply KitStpExact.both
  · exact cs
  simp only [bumpState,oc]

def before (s : State) :=
  skipState ([4463,4464,769] ++ IsaWitness.Forms.Impl.Mem.accSites s.regs) s

theorem before_low [Reads.Facts] {s t : State} {L : Lab} (lo : Low L s t)
    (sys : Agree sysReadsNs s.regs t.regs) : Low L (before s) (before t) := by
  unfold before
  rw [KitStpExact.accSites_eq_ns sys]
  refine ⟨?_, ?_, skipState_choiceOcc_congr _ lo.occ, ?_, ?_, ?_⟩
  all_goals simp only [KitTwoRunStep.skipState_regs, skipState_choiceState, skipState_mem]
  · exact lo.regs
  · exact lo.choice
  · exact lo.mem
  · exact lo.inv
  · exact lo.inv'

theorem run (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (rn : Rn.toNat ≠ 31) (s : State) (D : AccessDescriptor) (hd : drawn s D)
    (t : State) (hc : (storeCall dsz Rn Rt off D s.regs).run (before s) = .ok () t) :
    (IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off).run s = .ok () { t with regs := storeRegs t.regs } := by
  have ht : (Rn.toNat != 31) = true := by simpa using rn
  unfold drawn at hd
  dsimp only at hd
  unfold IsaWitness.Forms.Impl.LdstKit.storeUProg
  rw [KitStpExact.bump, KitStpExact.bump, ht]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [hd, KitStpExact.skip, run_peek]
  unfold IsaWitness.Forms.Impl.LdstKit.baseProg
  rw [ite_eq_right_of_eq_false _ _ (eq_false rn), run_peek, run_peek]
  rw [run_call _ _ _ () t (by
    rw [KitTwoRunStep.skipState_regs]
    exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.speTail
  rw [run_test]
  split
  · rename_i h
    rw [run_setRegs]
    simp only [storeRegs] at h ⊢
    simp only [h, ↓reduceIte]
    rfl
  · rename_i h
    simp only [storeRegs] at h ⊢
    simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    rfl

end CertiFFI.Card.Rules.Release.Export.KitStoreExact
end
