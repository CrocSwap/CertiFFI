/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.ExclReads
public import CertiFFI.Card.Execution.Release.Export.ProfileExclusive
public import IsaWitness.Release.Export.UserReadAlignProjection
public import CertiFFI.Card.Execution.Release.Export.ExclPairSuccess
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Release.Instruction.Syndrome
open IsaWitness.Forms IsaWitness.Forms.Impl
open LoadStore.Exclusive ExclPairLoad ExclStoreCU BranchOrder
open CertiFFI.Card.Execution.Release.Export.Profile
namespace PairOrder
theorem peekAt {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ r, PairOrder (k (f r))) :
    PairOrder (.peek f k) := by
  intro W x ks sup hd he hc hs hf G ha t hi hg
  cases hc with | peek hk => ?_
  cases hs with | peek sk => ?_
  cases hf with | peek fk => ?_
  exact h t.regs sup hd he (hk _) (sk _) (fk _) _ (ha _) t hi ⟨hg, rfl⟩
open IsaWitness.Std.Translate.Proof
private theorem ret {p : Prog} (h : Prog.Returns p) : PairOrder p := by
  intro W x ks sup hd he hc hs hf G ha t hi hg
  obtain ⟨_,ok⟩ := h t
  rw [ok]
  trivial

theorem setX_returns (rt : BitVec 5) (d : BitVec 64) {p : Prog} (h : Prog.Returns p) :
    Prog.Returns (setX rt d p) := by
  intro s
  exact h _

theorem base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, PairOrder (k a)) :
    PairOrder (baseProg rn k) := by
  unfold baseProg
  split
  · exact bump (skip (test (call (fun _ h => h) (fun _ => peek h)) (peek h)))
  · exact peek h

theorem abort (addr : BitVec 64) (a : AccessDescriptor) (l : a.ls64 = false)
    (g : (a.acctype == .AccessType_IFETCH) = false) {k : Unit → Prog} :
    PairOrder (.call (fun _ => .exc (.alignmentAbort addr a)) k) := by
  intro W x ks sup hd he hc hs hf G ha s hi hg
  obtain ⟨t, taken, ep, proj⟩ := alignmentAbort_taken_with_terminal a addr l
    (abort_projection_terminal hi.1.1.1 g s rfl)
  change (Exc.alignmentAbort addr a).run s = _ at taken
  change RunOK2 _ _ _ (((Exc.alignmentAbort addr a).run >>= fun v => (k v).run) s)
  apply IsaWitness.Cycle.Proof.User.Syndrome.runOK2P_of_taken (t := t)
  · change EStateM.bind _ _ _ = _
    rw [EStateM.bind, taken]
  exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hi)⟩

theorem load (ar : Bool) (sz : Nat) (unk : Bool) (rn rt rt2 : BitVec 5) :
    PairOrder (exclLoadPairProg ar sz unk rn rt rt2) := by
  have spe := ProfileOrder.speReturns (ExclPairLoad.exclArBit ar) 1#1 0#1 true
  unfold exclLoadPairProg Impl.Mem.accExLDSTProg Impl.Mem.accDescProg
  apply bump
  apply bump
  apply choice
  · intro _ _
    exact ⟨_, rfl⟩
  intro D
  apply skip
  apply peekAt
  intro r
  apply base
  intro addr
  refine call (fun _ h => h) fun _ => ?_
  split
  · split
    · exact choice (by trivial) fun v => ret (setX_returns rt v spe)
    · intro W x ks sup hd he hc hs hf G ha t hi hg
      exact (show False from (ha.1 t hg).1.1.1).elim
  · split
    · refine call (fun _ h => h) fun data => ?_
      unfold BigEnd.bigEndProg
      apply bump
      apply skip
      apply peek
      intro regs
      split <;> exact ret (setX_returns rt _ (setX_returns rt2 _ spe))
    · dsimp only
      split
      · exact abort addr _ rfl rfl
      · rename_i aligned
        exact exclReads64 rt rt2 addr _ rfl rfl (by simpa using aligned) spe

theorem decode (b ar : Bool) (sz : Nat) (rn rt rt2 : BitVec 5) :
    PairOrder (exclLoadPairCUProg b ar sz rn rt rt2) := by
  have good (u : Bool) := eod (P := pairSupport) b (load ar sz u rn rt rt2)
  unfold exclLoadPairCUProg cuStep
  split
  · refine choice (by change (0 : Int) ≤ 2; decide) fun rank => ?_
    split
    · exact eod b stop
    · exact eod b fail
    · apply good
  · exact good false
end PairOrder
end CertiFFI.Card.Execution.Release.Export.Faults
