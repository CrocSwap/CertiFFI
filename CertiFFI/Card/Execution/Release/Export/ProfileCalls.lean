/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.PrimitiveGuards
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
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
open CertiFFI.Card.Execution.Proof.Faults IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.ModelIface.Arch.S3ProfileOff IsaWitness.ModelIface.Step.S3Profile

private theorem ambientDisjoint :
    ∀ k ∈ errorOrderUserLocs, ∀ l ∈ CycleAmbient, LocAlg.overlap k l = false := by
  unfold errorOrderUserLocs CycleAmbient
  decide +kernel

theorem profileInvariant {W : Footprint} {r u : State} (dis : W.Pairwise Exception.Disj)
    (ambient : ∀ l ∈ CycleAmbient.tail, l ∈ W) (hi : ExecInvP W r u) (op : ProfOp) :
    ∃ t, (Call.profile op).run u = .ok () t ∧ ExecInvP W r t := by
  have hw := hi.1.1.1
  obtain ⟨t, hrun, _, _, _, _, rest⟩ :=
    IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff u op hw.1.1.off hw.1.1.user
  obtain ⟨v, eq, strong⟩ := IsaWitness.ModelIface.Step.S3Profile.Facts.profile_ok
    IsaWitness.Export.C2.cfgAtControlLocal dis hi.1 op ambient
  cases hrun.symm.trans eq
  refine ⟨t, hrun, strong, fun k hk => LocAlg.agreeAt_trans (hi.2 k hk) (LocAlg.agreeAt_symm ?_)⟩
  unfold LocAlg.AgreeAt
  calc
    k.copy t.regs u.regs = k.copy t.regs (Footprint.restore CycleAmbient u.regs t.regs) := by
      rw [rest]
    _ = Footprint.restore CycleAmbient u.regs (k.copy t.regs t.regs) :=
      LocAlg.copy_restore_comm (ambientDisjoint k hk) _ _ _
    _ = u.regs := by rw [LocAlg.copy_self, rest]

theorem profileErrorCalls {W : Footprint} {r : State} (term : ∀ {α : Type}, Call α → Prop)
    (dis : W.Pairwise Exception.Disj) (ambient : ∀ l ∈ CycleAmbient.tail, l ∈ W) :
    ErrorCalls @ErrorCallQ W [.profile] r @term := by
  intro α a u hk hi _
  cases a with
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | profile op =>
    obtain ⟨t, hrun, post⟩ := profileInvariant dis ambient hi op
    rw [hrun]
    exact ⟨fun _ => post, fun _ => trivial⟩
  | _ => simp [Call.kind] at hk

theorem profileErrorCalls_of_census {f : Form} {w : FormWitness f} {r : State}
    (term : ∀ {α : Type}, Call α → Prop) (fp : CensusFpOK w)
    (op : CallKind.profile ∈ w.effects.calls) :
    ErrorCalls @ErrorCallQ (censusWritesFp w) [.profile] r @term :=
  profileErrorCalls @term fp.2.2.2.1 (fun _ hl =>
    List.mem_insert_of_mem (List.mem_append_right _ (profile_mem_callWrites op hl)))

end CertiFFI.Card.Execution.Release.Export.Faults
