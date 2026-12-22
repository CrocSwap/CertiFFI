/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.L3A.MidNoDataV3
public import CertiFFI.Card.Execution.Release.Export.RetryTrace
public import CertiFFI.Card.Execution.Release.Export.FetchNoDataV3

/-! # User L2 (M10) A SEE retry contributes exactly the instruction fetch events. -/

open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.Leak.L3A
open IsaWitness.ModelIface.Step.Export.UserCycleEvents
open IsaWitness.Cycle.Proof.S3V2.SeeRetry
set_option autoImplicit false

public section
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
  [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {f x r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
  {d : DecodedForm inv} {cs : Case d.witness.spec.Fields} {e : exception}

/-- The fetch is isolated without assuming that its event delta is empty. -/
theorem retry_fetch_events (H : S3HypG fullInventory inv s c acc)
    (reach : ReachExec s f x drawn w) (hc : cs ∈ d.witness.spec.cases)
    (hrun : (cs.prog real d.fields).run x = .error (.User e) r) (see : IsSEE e = true) :
    ∃ b, ReachFetch s b drawn ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) b = .ok (.__A64, w) f ∧
      b.events = s.events ∧ r.events = f.events := by
  obtain ⟨b, pre, fetch, mid⟩ := reach
  refine ⟨b, pre, fetch, IsaWitness.Cycle.Proof.User.Translation.events_of_reachFetch H pre, ?_⟩
  exact (seeRaised_events H (d := d) hc hrun see).trans (IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.L3A.MidNoDataV3.mid_events .__A64 w f () x mid)

theorem retry_noDataV3 [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    (H : S3HypFullG fullInventory inv s c acc) (wr : WitnessedRetry inv s c acc)
    (reach : ReachExec s f x drawn w) (hd : classify inv w = some d)
    (hc : cs ∈ d.witness.spec.cases) (ctx : cs.ctx.Holds x.regs)
    (hrun : (cs.prog real d.fields).run x = .error (.User e) r) (see : IsSEE e = true)
    (fetchOnly : ∀ b, ReachFetch s b drawn →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) b = .ok (.__A64, w) f →
      EventsPrefix b f ∧ NoSveData b f ∧ dataVATraceV3 (eventDelta b f) = []) :
    (EventsPrefix s r ∧ NoSveData s r ∧ dataVATraceV3 (eventDelta s r) = []) ∧
      RetryOutcome real inv w r := by
  refine ⟨?_, hF.s3_partSeeRetryV2_proved real inv s c acc H wr f x drawn w d reach hd
    cs hc ctx e r hrun see⟩
  obtain ⟨b, pre, fetch, before, after⟩ :=
    retry_fetch_events H.toS3HypG reach (d := d) hc hrun see
  exact noDataV3_trans (noDataV3_of_events_eq before)
    (noDataV3_trans (fetchOnly b pre fetch) (noDataV3_of_events_eq after))

end
end CertiFFI.Card.Execution.Release.Export.Retry
