/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.PairCalls
public import CertiFFI.Card.Execution.Release.Export.ProfileCalls
public import CertiFFI.Card.Execution.Release.Export.ReadCalls
public import CertiFFI.Card.Execution.Release.Export.WriteCalls
public import CertiFFI.Card.Execution.Release.Export.Monitor
public import CertiFFI.Card.Execution.Release.Export.FaultOrderProfile
public import CertiFFI.Card.Execution.Release.Export.CheckedProfileFamilies
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ nonDirect simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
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
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open CertiFFI.Card.Execution.Release.Export.Profile
open CertiFFI.Card.Execution.Release.Export.FaultOrderProfile

def memoryKinds : List CallKind :=
  [.read, .readP, .write, .writeP, .setExclusive, .profile] ++ simpleKinds

def orderedExclusive := formsOrdered ++ formsExclusive.take 6

theorem orderedKinds : ∀ f ∈ orderedExclusive,
    ((fullInventory f).map fun w => w.effects.calls.all (memoryKinds.contains ·)) = some true := by
  decide +kernel

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

omit [SailReal.Laws real] in
theorem memorySubsetCalls {ks : List CallKind} (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (_form : ExecForm real inv w x r d cs)
    (sub : ∀ k ∈ ks, k ∈ d.witness.effects.calls)
    (kinds : ∀ k ∈ ks, k ∈ memoryKinds) :
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      ks x @PartTakenTerm := by
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have back := (facts.reachExec_execInv H reach).2.1
  have mem := facts.memPremises_reachExec H reach H.memCfg
  have fp := (facts.census_enc_v2 inv s c acc H _ _ d.inInv).1
  intro α a u hk
  have member := sub _ hk
  have h := kinds _ hk
  simp only [memoryKinds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (hr | hp | hw | hwp | he | hprof) | simple
  · exact CertiFFI.Card.Execution.Release.Export.ReadCalls.readErrorCalls back mem _ a u (List.mem_singleton.mpr hr)
  · exact CertiFFI.Card.Execution.Release.Export.ReadCalls.readPairErrorCalls back mem _ a u (List.mem_singleton.mpr hp)
  · exact CertiFFI.Card.Execution.Release.Export.WriteCalls.writeErrorCalls back mem _ a u (List.mem_singleton.mpr hw)
  · exact CertiFFI.Card.Execution.Release.Export.PairCalls.writePairErrorCalls back mem _ a u (List.mem_singleton.mpr hwp)
  · exact CertiFFI.Card.Execution.Release.Export.Monitor.monitorErrorCalls_of_census _ fp back mem (he ▸ member) a u (by simp [he])
  · exact profileErrorCalls_of_census _ fp (hprof ▸ member) a u (List.mem_singleton.mpr hprof)
  exact CertiFFI.Card.Execution.Release.Export.Primitive.simpleCalls _ _ a u simple

omit [SailReal.Laws real] in
theorem nonDirectMemoryCalls (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (_form : ExecForm real inv w x r d cs)
    (kinds : ∀ k ∈ nonDirect d.witness.effects.calls, k ∈ memoryKinds) :
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      (nonDirect d.witness.effects.calls) x @PartTakenTerm := by
  exact memorySubsetCalls H reach _form (fun _ hk => (List.mem_filter.mp hk).1) kinds

omit [SailReal.Laws real] in
theorem memoryCalls (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (_form : ExecForm real inv w x r d cs)
    (kinds : ∀ k ∈ d.witness.effects.calls, k ∈ memoryKinds) :
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      (nonDirect d.witness.effects.calls) x @PartTakenTerm :=
  nonDirectMemoryCalls H reach _form (fun k hk => kinds k (List.mem_filter.mp hk).1)

theorem orderedExit (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (h : d.form ∈ orderedExclusive) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have canon := H.invCanon _ _ d.inInv
  have ks := orderedKinds _ h
  rw [canon] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  have sub : d.form ∈ formsProfileFamilies := by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_right _ h
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take h))
  have checked := faultOrder_of_checkedProfile checkedProfileFamilies _ sub _ canon
  obtain ⟨quiet, arg⟩ := checked.2.2 cs form.1 real d.fields
  exact exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, arg _, quiet, memoryCalls H reach form ks⟩)

end CertiFFI.Card.Execution.Release.Export.Faults
