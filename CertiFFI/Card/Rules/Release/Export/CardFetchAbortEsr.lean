/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.Export.CardFetchAbort
public import CertiFFI.Card.Execution.Release.Export.SveEsr
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import CertiFFI.Card.Execution.Cycle.Export.MemFetchProj

/-!
# IsaWitness.Release.Export.CardFetchAbortEsr

D2376 V2f-2a: the syndrome of the instruction-abort entry a faulting EL0 fetch takes
(`UserFetchFaultAt.fetchFault_at`, `CardFetchAbort.el_ne0_fetchAbort`). The entry's record is an
`Exception_InstructionAbort` and its `ESR_ELx.EC` (bits 31:26, at the entry level) is `0x20`,
instruction abort from a lower exception level. The EC comes from the model's own
`AArch64_ExceptionClass` read, as the receipt records it (the route of `SveV1.abortEsr`).
-/

@[expose] public noncomputable section

open CertiFFI.Card.Execution.Release.Export.FetchFaultAt
open CertiFFI.Card.Rules.Release.Export.CardFetchAbort
set_option autoImplicit false

open Sail ArmFull ArmFull.Functions

namespace CertiFFI.Card.Rules.Release.Export.CardFetchAbortEsr

open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Release
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.S3Fetch

/-- **D2376 V2f-2a.** The instruction-abort entry of a faulting fetch from a cycle start `s` at
EL0 reports `ESR_ELx.EC = 0x20` at its level, with an `Exception_InstructionAbort` record. -/
theorem fetchAbort_ec [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts] [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon inv : InventoryWitnesses} {s s4 tE : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : S3HypG canon inv s c acc) (hreach : ReachFetch s s4 drawn)
    (henc : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (hout : ExceptionOutcomeFrom fetchEntryFp .instrAbort s4 tE) :
    ((Boundary.entryEsr tE).toNat >>> 26) % 64 = 0x20 ∧
    ∃ (el : BitVec 2) (rec : ExceptionRecord),
      tE.regs.PSTATE.EL = el ∧ rec.exceptype = .Exception_InstructionAbort ∧
      Boundary.entryEsr tE = tE.regs.bank_BitVec_64 (esrOf el) := by
  have ec : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts := inferInstance
  have feat : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts := inferInstance
  obtain ⟨el, rec, ret, off, levels, hcls, ht, receipt, -⟩ := hout
  have kind : rec.exceptype = .Exception_InstructionAbort := by
    cases h : rec.exceptype <;> simp [ExceptionClass.ofException, h] at hcls ⊢
  have bank : Boundary.entryEsr tE = tE.regs.bank_BitVec_64 (esrOf el) := by
    unfold Boundary.entryEsr
    rw [ht]; rcases levels with rfl | rfl | rfl <;> rfl
  refine ⟨?_, el, rec, ht, kind, bank⟩
  obtain ⟨v, hR4, -, -, -⟩ :=
    CertiFFI.Card.Execution.Cycle.Export.MemFetchProj.reachFetch_frame H hreach
  have el4 : s4.regs.PSTATE.EL = s.regs.PSTATE.EL := by rw [hR4]; rfl
  have nrw4 : s4.regs.PSTATE.nRW = s.regs.PSTATE.nRW := by rw [hR4]; rfl
  have enc4 : s4.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» := by rw [hR4]; rfl
  have feat4 : ∀ f, featureAt s4.regs f = featureAt s.regs f := by intro f; rw [hR4]; rfl
  have user := H.ready
  obtain ⟨q, _, reads, _, _, _, _, esr, _⟩ := receipt
  have rep : reports rec = true := by simp only [reports, kind]; rfl
  rw [bank, esr rep]
  have lower : s4.regs.PSTATE.EL.toNat < el.toNat := by
    rw [el4, user.el0]; rcases levels with rfl | rfl | rfl <;> decide
  have mode := feat.usingAArch32_false s4 (by rw [nrw4]; exact user.aarch64)
    (by simp [feat4, user.aa64el0])
  have enc : s4.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [enc4]; exact henc
  have cls := ec.exceptionClassLowerV2 .Exception_InstructionAbort 32 el s4 rfl lower mode enc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, query, _⟩ := reads
  obtain ⟨_, ok, _⟩ := query rep
  have same : entryExc el rec q.nv2 = rec := by
    have ne : (Exception.Exception_InstructionAbort == Exception.Exception_NV2DataAbort) =
        false := by decide
    simp [entryExc, kind, ne]
  rw [same, kind] at ok
  obtain ⟨_, actual, _⟩ := cls
  rw [ok] at actual
  have hq : q.ec = (32 : Int) := by
    injection actual with eq
    exact congrArg Prod.fst eq
  rw [esrValue_class, hq]
  decide


section card

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts] [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {u : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- **D2376 V2f-2a.** `CardFetchAbort.el_ne0_fetchAbort` at a cycle start whose `__ThisInstrEnc`
is not T16 (the end-of-instruction state of an A64 instruction): on the abort arm the cycle-end
state reports `ESR_ELx.EC = 0x20` at its level (the entry's syndrome, kept by the end of the
instruction), with an `Exception_InstructionAbort` record. -/
theorem el_ne0_fetchAbort_ec [IsaWitness.ModelIface.Step.StepFacts]
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u)
    (hal : u.regs._PC.toNat % 4 = 0)
    (hall : ∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc true) u.regs._PC).alts, alt.outcome = .fault k lvl)
    (henc : u.regs.«__ThisInstrEnc» ≠ .__T16)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls u s') ∨
    ∃ (s4 tE : State) (drawn : __InstrEnc × BitVec 32),
      ReachFetch u s4 drawn ∧
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExceptionOutcomeFrom fetchEntryFp .instrAbort s4 tE ∧ SyncEnd tE s' ∧
      projRegs s' = projRegs u ∧
      ((Boundary.entryEsr s').toNat >>> 26) % 64 = 0x20 ∧
      Boundary.entryEsr s' = Boundary.entryEsr tE ∧ s'.regs.PSTATE.EL = tE.regs.PSTATE.EL := by
  rcases CertiFFI.Card.Rules.Release.Export.CardFetchAbort.el_ne0_fetchAbort (H := H) (hCfg := hCfg)
      (wr := wr) (hS := hS) (hal := hal) (hall := hall) (hrun := hrun) (hel := hel)
    with hirq | ⟨s4, tE, drawn, hRF, hF, hout, hend, hproj, -⟩
  · exact .inl hirq
  obtain ⟨tE', hF', -, hpost, -⟩ :=
    CertiFFI.Card.Execution.Release.Export.FetchFaultAt.fetchFault_at H hRF hal hall
  rw [hF] at hF'
  have htE : tE' = tE := by injection hF' with _ h; exact h.symm
  subst htE
  obtain ⟨hec, -⟩ := fetchAbort_ec H.toS3HypG hRF henc hout
  have idle := hpost.1
  have branch := hpost.2.2.2.1
  have hesr := IsaWitness.Std.SveV1.takenEsr idle branch hend.1
  have hlev := (IsaWitness.Std.SveV1.takenBank idle branch hend.1).2.1
  refine .inr ⟨s4, tE', drawn, hRF, hF, hout, hend, hproj, ?_, hesr, hlev⟩
  rw [hesr]; exact hec

end card

end CertiFFI.Card.Rules.Release.Export.CardFetchAbortEsr
