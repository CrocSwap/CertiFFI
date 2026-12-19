/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.InstructionFetch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Execution.Release.Export.Retry
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2 IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.ModelIface.Step.Leak.L3A
set_option autoImplicit false
set_option linter.unusedSectionVars false
public section
open IsaWitness.Cycle.Proof.S3V2.SeeRetry
open IsaWitness.Std.Leak (dataVATraceV3 eventDelta)
variable [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
private theorem decode_end (s : State) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa : featureAt s.regs .FEAT_AA64EL0 = true) (ok : btiFault s = false) :
    __ArmCertEndOfDecode () s = .ok () s := by
  cases h : featureAt s.regs .FEAT_BTI
  · exact hEod.eod_off s h
  · rw [hEod.eod_on_btc s h nrw aa, hEod.btc_run s h nrw aa, ok]
    rfl

/-- In the absence of a branch-target fault, only a classified retry program
can contribute data. The undefined and reserved-hint tails preserve events. -/
theorem retryDecode_noDataV3 {real : Type} [SailReal real]
    {inv : InventoryWitnesses} {r : State} {w : BitVec 32}
    (out : RetryOutcome real inv w r) (ok : btiFault r = false)
    (prog : ∀ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      classifyAbove inv (Register.SEE.get r.regs) w = some d →
      cs ∈ d.witness.spec.cases → cs.ctx.Holds r.regs → UserReady d.form r →
      let t := resultState ((cs.prog real d.fields).run r)
      EventsPrefix r t ∧ NoSveData r t ∧ dataVATraceV3 (eventDelta r t) = []) :
    let t := resultState ((__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r)
    EventsPrefix r t ∧ NoSveData r t ∧ dataVATraceV3 (eventDelta r t) = [] := by
  dsimp only
  rcases out with ⟨d, cs, cl, hc, ctx, ready, _, _, _, eq, _⟩ |
      ⟨_, _, ready, _, eq⟩ | ⟨_, _, _, ready, _, eq⟩
  · rw [eq]
    exact prog d cs cl hc ctx ready
  · have u := ready.1.user
    rw [eq]
    apply noDataV3_of_events_eq
    simp only [Bind.bind, EStateM.bind, decode_end r u.aarch64 u.aa64el0 ok]
    rfl
  · have u := ready.1.user
    let q := BtiStep.bumpsState [4018] { r with regs := Register.SEE.set 104 r.regs }
    have hd := decode_end q u.aarch64 u.aa64el0 ok
    rw [eq]
    apply noDataV3_of_events_eq
    simp only [EStateM.bind, hd, q]
    rfl

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hFW : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
variable [hA : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
  [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
theorem retryPath_noDataV3 {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : ArchFacts.CfgAtControlLocal) (hS4 : s4_fetchInstr_stmt)
    (H : S3HypFullG fullInventory inv s c acc) (host : Translate.runVal (TranslationRegime EL0) s
        = some .Regime_EL20)
    (wr : WitnessedRetry inv s c acc) {f x r : State} {drawn : __InstrEnc × BitVec 32} {w :
        BitVec 32}
    (reach : ReachExec s f x drawn w) {d : DecodedForm inv} (hd : classify inv w = some d)
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases) (ctx : cs.ctx.Holds x.regs)
    {e : exception} (hrun : (cs.prog real d.fields).run x = .error (.User e) r) (see : IsSEE e =
        true)
    (ok : btiFault r = false)
    (prog : ∀ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      classifyAbove inv (Register.SEE.get r.regs) w = some d →
      cs ∈ d.witness.spec.cases → cs.ctx.Holds r.regs → UserReady d.form r →
      let t := resultState ((cs.prog real d.fields).run r)
      EventsPrefix r t ∧ NoSveData r t ∧ dataVATraceV3 (eventDelta r t) = []) :
    let t := resultState ((__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r)
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨pre, out⟩ := retry_noDataV3 H wr reach hd hc ctx hrun see (fun b rf hf => by
    obtain ⟨p, n, tr, _⟩ := instructionFetch_noDataV3 hCL hS4 host H rf hf
    exact ⟨p, n, tr⟩)
  exact noDataV3_trans pre (retryDecode_noDataV3 out ok prog)

end
end CertiFFI.Card.Execution.Release.Export.Retry
