/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.BranchTailDefs
public import CertiFFI.Card.Execution.Release.Export.Breakpoint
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
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Forms.Impl.Forms.Branch

theorem restartW {W : Footprint} {x t : State} (hw : ExecW x t) : ExecInvW W t t := by
  obtain ⟨ready, frame, kmc, it, _, _⟩ := hw
  have ti : TakenInv t t :=
    ⟨rfl, fun _ hn => (hn rfl).elim,
      fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ ht => ht⟩
  exact ⟨⟨⟨ready, frame, kmc, it, fun _ => rfl, ti⟩,
    fun k _ => LocAlg.copy_self k _⟩, RestoreAlg.Facts.restore_self (hMF := inferInstance) _ _⟩

namespace BranchTail

theorem done : BranchTail .done := fun _ _ _ _ => ⟨_, rfl⟩

theorem write {g fp} {k : Prog} (h : BranchTail k) :
    BranchTail (.setRegs g fp k) := by
  intro W x t hd hs hf hw
  cases hs with | setRegs hc hk =>
    cases hf with | setRegs fr fk =>
      have leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
      have after : ExecW t {t with regs := g t t.regs} :=
        leaves.prog_runOK_execInvTS_sets (E := fun _ => True) (cs := []) (rks := [])
          (Q := fun _ _ => True) (Term := fun _ => False) t W hd
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
          (.setRegs g fp .done) (.inr ⟨.done, .done⟩) (ProgSetsSatI.setRegs hc .done)
          (.setRegs .done) (.setRegs .done) trivial (.setRegs fr .done) trivial t (restartW hw)
      exact h hd hk fk after

theorem bump {site : Nat} {k : Prog} (h : BranchTail k) : BranchTail (.bump site k) := by
  intro W x t hd hs hf hw
  cases hs with | bump hk =>
    cases hf with | bump fk =>
      rw [run_bump_l2]
      have hi := restartW (W := W) hw
      exact h hd hk fk (execInvW_of_sameRegs_takenInv' (t := bumpState site t) hi rfl
        (takenInv_congr' rfl rfl hi.1.1.2.2.2.2.2)).1.1

theorem skip {sites : Regs → List Nat} {k : Prog} (h : BranchTail k) :
    BranchTail (.skip sites k) := by
  intro W x t hd hs hf hw
  cases hs with | skip hk =>
    cases hf with | skip fk =>
      rw [run_skip_l2]
      generalize sites t.regs = ns
      induction ns generalizing x t with
      | nil => exact h hd hk fk hw
      | cons i _ ih =>
        have hi := restartW (W := W) hw
        exact ih (t := bumpState i t) (execInvW_of_sameRegs_takenInv' (t := bumpState i t) hi rfl
          (takenInv_congr' rfl rfl hi.1.1.2.2.2.2.2)).1.1

theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ a, BranchTail (k a)) :
    BranchTail (.peek f k) := by
  intro W x t hd hs hf hw
  cases hs with | peek hk =>
    cases hf with | peek fk => exact h _ hd (hk _) (fk _) hw

theorem test {c : State → Bool} {a b : Prog} (ha : BranchTail a) (hb : BranchTail b) :
    BranchTail (.test c a b) := by
  intro W x t hd hs hf hw
  cases hs with | test h1 h2 =>
    cases hf with | test f1 f2 =>
      rw [run_test_l2]
      split
      · exact ha hd h1 f1 hw
      exact hb hd h2 f2 hw

theorem profile (op : ProfOp) {k : Unit → Prog} (h : BranchTail (k ())) :
    BranchTail (.call (fun _ => .profile op) k) := by
  intro W x t hd hs hf hw
  cases hs with | call hk =>
    cases hf with | call fk =>
      have dis : CycleAmbient.tail.Pairwise Exception.Disj := by
        unfold Exception.Disj
        decide +kernel
      obtain ⟨u, hr, ok⟩ := IsaWitness.ModelIface.Step.S3Profile.Facts.profile_ok
        IsaWitness.Export.C2.cfgAtControlLocal dis (restartW hw) op (fun _ hm => hm)
      change ∃ z, EStateM.bind (Call.profile op).run (fun v => (k v).run) t = .ok () z
      rw [EStateM.bind, hr]
      exact h hd (hk ()) (fk ()) ok.1.1

theorem target (addr : BitVec 64) (kind : BranchType) (cond : Bool) :
    BranchTail (branchProg addr kind cond) := by
  unfold branchProg
  refine write (skip (peek fun a => ?_))
  have hw : BranchTail (writeTarget a) := write done
  apply test
  · apply profile
    apply test
    · apply profile
      exact hw
    · exact hw
  · apply test
    · apply profile
      exact hw
    · exact hw

theorem directLink (imm : BitVec 26) : BranchTail (BL.linkAndBranch imm) :=
  peek fun _ => write (peek fun _ => target _ _ _)

theorem indirectLink (addr : BitVec 64) : BranchTail (Indirect.linkTarget addr) :=
  peek fun _ => write (write (target _ _ _))

theorem jump (rn : BitVec 5) (addr : BitVec 64) : BranchTail (Indirect.takeTarget rn addr) :=
  peek fun _ => write (target _ _ _)

theorem ret (addr : BitVec 64) : BranchTail (Return.tail addr) :=
  write (target _ _ _)

end BranchTail
end CertiFFI.Card.Execution.Release.Export.Faults
