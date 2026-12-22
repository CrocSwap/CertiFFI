/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.RestoreAlg
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Card.Execution.Release.Export.FormErrorProjDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.L5CProjections
public import CertiFFI.Card.Execution.Release.Export.FaultCases
public import CertiFFI.Card.Execution.Release.Export.Retry
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP1
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

/-! # User Lane L5C (`#208` `FormErrorProjection`): specialize `ErrorQuiet` via `ExecInvP` -/

@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Cycle.Proof.User.Syndrome
open CertiFFI.Card.Execution.Release.Export.Faults
open CertiFFI.Card.Execution.Release.Export.L5CProjections
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.FormErrorProj
set_option autoImplicit false
set_option maxHeartbeats 800000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

/-- A retry may have changed SEE. Restart the footprint at the actual form start, so it need not
include SEE merely to account for the preceding attempt. -/
theorem execInvP_of_form {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc) {sF sX r : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (W : Footprint) : ExecInvP W r r := by
  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have hi := (hF.reachExec_execInv H reach).1
  apply execInvP_start
  refine ⟨?_, IsaWitness.Std.Exception.restore_self (hMF := instForArch) _ _⟩
  rcases form.2.2 with ⟨_, rfl⟩ | ⟨d0, c0, e, cl, hc, ctx, he, hs, _⟩
  · exact hi
  · have hw := (hF.seeRetryInv_of_link H.invCanon
      (hF.drawsSafe_s3_free _ _ _ _ H) cl hc ctx he hs hi).1.1
    have ti : TakenInv r r :=
      ⟨rfl, fun _ hn => (hn rfl).elim,
        fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ ht => ht⟩
    exact ⟨⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun _ => rfl, ti⟩,
      fun k _ => LocAlg.copy_self k _⟩

/-- Specialize `ErrorQuiet` for form entry using the reachable initial execution invariant. -/
theorem otherFormRegs_of_facts {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc)
    (facts : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs →
      FormErrorFacts r (cs.prog real d.fields)) : OtherFormRegs real inv s := by
  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  intro sF sX drawn w r d cs reach form args u
  obtain ⟨W, ws, ks, rs, term, hd, hw, hws, call, last, hr, quiet, hwrites, hcalls, hraises, hfr⟩ :=
    facts sF sX drawn w r d cs reach form
  have safe := hF.drawsSafe_s3_free _ _ _ _ H d.form d.witness d.inInv real cs form.1 d.fields
  have init := execInvP_of_form H reach form W
  have err := fun {e : exception} (he : (cs.prog real d.fields).run r = .error (.User e) u) =>
    error_projection (E := TakenRegs r) (Q := @LandScopeQ357S) (Term := @term)
      r W hd hw hws call last hr _ quiet hwrites hcalls hraises safe hfr args init he
  constructor
  · intro e he hk _
    have no : IsExceptionTaken e = false := by
      cases e <;> simp [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken] at hk ⊢
    simpa only [no, Bool.false_eq_true, ite_false] using err he
  · intro he
    simpa only [TakenRegs, IsExceptionTaken, ite_true] using err he

end CertiFFI.Card.Execution.Release.Export.FormErrorProj
end
