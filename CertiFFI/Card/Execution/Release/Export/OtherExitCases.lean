/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.CheckedTable

open IsaWitness.Release.Export.Access (FpEntry TrapProjection)
open IsaWitness.Release.Export.Faults (DirectEntryProjection ErrorCallQ simpleKinds)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Cycle.Proof.User.Syndrome (FormExitFP ExactFormExit)
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.Profile
open IsaWitness.Release.Export.UserAccess CertiFFI.Card.Execution.Release.Export.Access CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] [SailReal.Laws real]
  {inv : InventoryWitnesses} {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {d : DecodedForm inv}
  {cs : Case d.witness.spec.Fields}
  [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
  [IsaWitness.ModelIface.ModelFacts.ForArch] [RestoreAlg.Facts] [RestoreCompose.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  (H : S3HypFullG fullInventory inv s c acc)
  (reach : ReachExec s f x drawn w) (form : ExecForm real inv w x r d cs)
  (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
  (entry : DirectEntryProjection)

include H reach form args entry

theorem static_exit
    (simple : IsaWitness.Release.Export.Proof.Effects.ErrorCalls @ErrorCallQ (censusWritesFp d.witness) simpleKinds x @PartTakenTerm)
    (mem : d.form ∈ formsFaultFamilies ∨ d.form ∈ integerForms) :
    FormExitFP (cs.prog real d.fields) x r := by
  apply ExactFormExit.fp
  have checked := checkedFaultFamilies.append checkedIntegerForms
  exact exit_of_faultCase H entry reach form args (.inr
    (checked.faultCase H reach form (List.mem_append.mpr mem) simple))

def ProfileCalls (W : Footprint) (r : State) : Prop :=
  ∀ ks : List CallKind, (∀ k ∈ ks, k ∉ censusExcludedCalls) → CallKind.takeException ∉ ks →
    IsaWitness.Release.Export.Proof.Effects.ErrorCalls @ErrorCallQ W ks r @PartTakenTerm

theorem profile_exit
    (calls : ProfileCalls (censusWritesFp d.witness) r)
    (hp : ProfileFaultForm d.witness) : FormExitFP (cs.prog real d.fields) x r := by
  apply ExactFormExit.fp
  exact exit_of_faultCase H entry reach form args
    (.inl (.inr ⟨@PartTakenTerm, hp.2.2 cs form.1 real d.fields, calls _ hp.1 hp.2.1⟩))

theorem census_exit
    (calls : ProfileCalls (censusWritesFp d.witness) r)
    (hc : CensusFaultForm d.witness) : FormExitFP (cs.prog real d.fields) x r := by
  have safe := hF.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have quiet := profileOrder_of_errorOrder (hc.2.2 cs form.1 real d.fields) safe
  apply ExactFormExit.fp
  exact exit_of_faultCase H entry reach form args
    (.inl (.inr ⟨@PartTakenTerm, quiet, calls _ hc.1 hc.2.1⟩))

/-- Specialize the computed form partition at the decoded witness. Remaining groups
are identified by membership, so callers can dispatch them separately. -/
theorem partition_exit [FpEntry]
    (simple : IsaWitness.Release.Export.Proof.Effects.ErrorCalls @ErrorCallQ (censusWritesFp d.witness) simpleKinds x @PartTakenTerm)
    (calls : ProfileCalls (censusWritesFp d.witness) r) (tr : TrapProjection)
    (sys : d.form ∉ residualOther) (st : d.form ∉ IsaWitness.Cycle.Proof.User.Lanes.formsStructureLoads)
      :
    FormExitFP (cs.prog real d.fields) x r ∨
    d.form ∈ formsCensusFamilies ∨ d.form ∈ formsSaturating0 ∨ d.form ∈ formsSaturating1 ∨
    d.form ∈ formsSaturating2 ∨ d.form ∈ formsSaturating3 ∨ d.form ∈ formsExclPair ∨
    d.form ∈ formsBranch := by
  have canon := H.invCanon _ _ d.inInv
  rcases other_forms canon sys st with hc | hp | hf | hi | ha | rest
  · exact .inr (.inl hc)
  · exact .inl (profile_exit H reach form args entry calls
      (checkedProfileFamilies _ hp _ canon))
  · exact .inl (static_exit H reach form args entry simple (.inl hf))
  · exact .inl (static_exit H reach form args entry simple (.inr hi))
  · exact .inl ((checkedFpFamilies tr).at_case H reach form args ha)
  · exact .inr (.inr rest)

end CertiFFI.Card.Execution.Memory.Lanes
