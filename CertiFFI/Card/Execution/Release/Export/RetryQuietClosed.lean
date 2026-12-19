/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.RetryJoin
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

/-! # User Lane L2 (`#131` `RetryQuietJoin`): Sail-closed retry path with empty V3 data trace -/

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2 IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.ModelIface.Step.Leak.L3A
open IsaWitness.Std.Leak (dataVATraceV3 eventDelta)
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.RetryQuietClosed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

private theorem skipState_events (ks : List Nat) (s : State) :
    (skipState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem skipSites_run_local (ks : List Nat) (s : State) :
    skipSites ks s = .ok () (skipState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    simp only [skipSites, Bind.bind, EStateM.bind, IsaWitness.Std.occLabel_run, ih, skipState]; rfl

private theorem callsNil_events_eq :
    ∀ {p : Prog}, p.Calls [] → p.DrawsSafe → ∀ s, (resultState (p.run s)).events = s.events
  | .done, _, _, _ => rfl
  | .raise _, _, _, _ => rfl
  | .setRegs _ _ _, .setRegs hk, hd, _ => callsNil_events_eq hk hd _
  | .bump _ _, .bump hk, hd, _ => callsNil_events_eq hk hd _
  | .skip ks k, .skip hk, hd, s => by
    simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      skipSites_run_local]
    exact (callsNil_events_eq hk hd (skipState (ks s.regs) s)).trans
      (skipState_events (ks s.regs) s)
  | .peek _ _, .peek hk, hd, s => callsNil_events_eq (hk _) (hd _) s
  | .test c kt ke, .test hkt hke, ⟨hdt, hde⟩, s => by
    simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
    split
    · exact callsNil_events_eq hkt hdt s
    · exact callsNil_events_eq hke hde s
  | .choose site gen k, .choose hk, ⟨hdraw, hd⟩, s => by
    obtain ⟨v, hv⟩ := IsaWitness.Std.undef_pure gen hdraw (nextLabel site s) (bumpState site s)
    simp only [Prog.run, Bind.bind, EStateM.bind, IsaWitness.Std.occLabel_run, hv]
    exact callsNil_events_eq (hk v) (hd v) (bumpState site s)
  | .call _ _, .call hmem _, _, s => nomatch hmem s

/-- **D1227 `RetryQuietJoin` (Row 131)**: composes `RetryDecodeV3`, `InstructionFetchV3`, and
`RetryNoDataV3` on an actual retry path when no higher classified form matches (undefined or
reserved-hint retry), with zero undischarged `prog` premise and zero `Facts` typeclasses. -/
theorem retryPath_noTarget_noDataV3_closed {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wr : WitnessedRetry inv s c acc) {f x r : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (reach : ReachExec s f x drawn w) {d : DecodedForm inv} (hd : classify inv w = some d)
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases) (ctx : cs.ctx.Holds x.regs)
    {e : exception} (hrun : (cs.prog real d.fields).run x = .error (.User e) r)
    (see : IsSEE e = true) (ok : btiFault r = false)
    (noTarget : classifyAbove inv (Register.SEE.get r.regs) w = none) :
    let t := resultState ((__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r)
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  retryPath_noDataV3 IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    H host wr reach hd hc ctx hrun see ok (fun _ _ hcl => by rw [noTarget] at hcl; cases hcl)

/-- **D1227 `RetryQuietJoin` (Row 131, classified non-call retry target)**: composes the actual
retry path through any classified retry target whose program makes no primitive calls (`Calls []`),
discharging `prog` directly from `DrawsSafe` with zero `Facts` typeclasses. -/
theorem retryPath_callsNil_noDataV3_closed {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wr : WitnessedRetry inv s c acc) {f x r : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (reach : ReachExec s f x drawn w) {d : DecodedForm inv} (hd : classify inv w = some d)
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases) (ctx : cs.ctx.Holds x.regs)
    {e : exception} (hrun : (cs.prog real d.fields).run x = .error (.User e) r)
    (see : IsSEE e = true) (ok : btiFault r = false)
    (hNil : ∀ (d' : DecodedForm inv) (cs' : Case d'.witness.spec.Fields),
      classifyAbove inv (Register.SEE.get r.regs) w = some d' →
      cs' ∈ d'.witness.spec.cases → (cs'.prog real d'.fields).Calls []) :
    let t := resultState ((__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r)
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  exact retryPath_noDataV3 IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    H host wr reach hd hc ctx hrun see ok fun d' cs' hcl hc' _ _ =>
      noDataV3_of_events_eq (callsNil_events_eq (hNil d' cs' hcl hc')
        (hF.drawsSafe_s3_free _ _ _ _ H d'.form d'.witness d'.inInv real cs' hc' d'.fields) r)

end CertiFFI.Card.Execution.Release.Export.RetryQuietClosed
end
