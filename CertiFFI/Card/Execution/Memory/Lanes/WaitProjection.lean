/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.WaitProjectionDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.StructureCase
public import CertiFFI.Card.Execution.Release.Export.SystemTable
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.UserObserved
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3TimedWait.Wfi
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (availableEL2)
open IsaWitness.Release.Export.Proof.Effects (TakenRegs)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes CertiFFI.Card.Execution.Proof.Lanes IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts



open IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User.Entry CertiFFI.Card.Execution.Proof.Entry
open CertiFFI.Card.Execution.Release.Export.Host CertiFFI.Card.Execution.Release.Export.SystemCases
open IsaWitness.Forms.Impl
open IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.ModelIface.Step.S3TimedWait IsaWitness.ModelIface.Step.S3DcVa
namespace Wait

theorem strong {W : Footprint} {x s : State} (hd : Quiet W) (h : ExecInvW W x s) :
    ExecInvP W x s := by
  refine ⟨h,fun k hk => ?_⟩
  classical
  let g : Regs → Regs := fun r => if r = x.regs then s.regs else r
  have fr : Footprint.Frames W g := fun r => by
    dsimp only [g]; split
    · next he => subst he; exact h.2
    · have ra : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts :=
        inferInstance
      exact ra.restore_self W r
  have same := LocAlg.frames_unchanged fr (hd k hk) x.regs
  simpa only [g, LocAlg.AgreeAt, ↓reduceIte] using LocAlg.agreeAt_symm same

theorem trap12 {W : Footprint} {x : State} (hd : Quiet W) :
    WfxEl12Trace W x (TakenRegs x) := by
  intro u mid t el rec hi kind regs mem tags lvl ht enabled receipt ed pa take
  have h := hi.1.1
  have hm : ExecInvW W x mid := execInvW_of_sameRegs_takenInv' hi regs
    (takenInv_congr' mem tags hi.1.1.2.2.2.2.2)
  have ready := hm.1.1.1
  have avail : haveEL mid.regs el = true := by
    rw [regs]
    rcases lvl with rfl | rfl
    · rfl
    exact availableEL2 (enabled rfl)
  obtain ⟨v,run,ep,proj⟩ := entryAt mid el rec ready (regs ▸ h.2.1)
    ⟨lvl.imp_right Or.inl,avail,fun he => by rw [regs]; exact enabled he,
      .inl (.inl (by rw [kind]; simp [EntryReportKind])),pa⟩
  rw [regs] at run
  cases run.symm.trans take
  have eq : projRegs mid = projRegs u := by unfold projRegs; rw [regs]
  exact fun _ => ⟨ep,proj.trans (eq.trans (projRegs_of_execInvP (strong hd hi)))⟩

theorem trap3 {W : Footprint} {x : State} (hd : Quiet W) :
    WfxEl3Callback W x (fun v => projRegs v = projRegs x) (TakenRegs x) := by
  intro u rec hi kind h3 _ pa
  have h := hi.1.1
  obtain ⟨v,run,ep,proj⟩ := entryAt u EL3 rec h.1 h.2.1
    ⟨.inr (.inr rfl),h.1.2.2.1,fun he => absurd he (by decide),
      .inl (.inl (by rw [kind]; simp [EntryReportKind])),pa⟩
  change AArch64_TakeException 3#2 rec _ 0 u = _ at run
  rw [run]
  exact ⟨by decide,fun _ => ⟨ep,proj.trans (projRegs_of_execInvP (strong hd hi))⟩⟩

theorem timed {W : Footprint} {x u : State}
    (dis : W.Pairwise Exception.Disj) (locs : ∀ l ∈ waitStateLocsTW, l ∈ W)
    (hd : Quiet W) (hi : ExecInvP W x u) (tw : TimedWait) :
    RunOK2 (ExecInvP W x) (fun v => projRegs v = projRegs x) (TakenRegs x)
      ((Call.userSys (.timedWait tw)).run u) := by
  have hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts := inferInstance
  have hEd : EdscrPreserved12 := fun el rec ret off s t hel hCtx hQuiet hBrbe hTake =>
    hEl3.takeException_preserves_edscr el rec ret off s t
      (hel.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) hCtx hQuiet hBrbe hTake
  have endOf : ∀ t, ExecInvW W x t → TakenRegs x t :=
    fun _ h nz => (nz h.1.1.1.1.user.el0).elim
  have res := timedWait_trace hEd dis locs hi.1 endOf (trap12 hd) (trap3 hd) tw
  cases hr : (Call.userSys (.timedWait tw)).run u with
  | ok _ v => rw [hr] at res; exact strong hd res
  | error e v => rw [hr] at res; cases e <;> exact res

end Wait
end CertiFFI.Card.Execution.Memory.Lanes
