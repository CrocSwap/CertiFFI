/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Exit
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResidencyR
public import CertiFFI.Card.Rules.Release.Export.D2049.IrqwV2f4Kit
public import CertiFFI.Card.Rules.Release.Export.CardFetchAbortExit
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitR

D2376 V3a-1 (sve-b): the card's exit classification over touched-byte residency
(`card_exit_irq_or_abort`). At body index `k` under `InvR` (the line invariant without a
residency assumption), a model cycle from `seeReset p` that ends above EL0 is one of:

* an IRQ/FIQ/SError entry; if the bytes the word touches are resident (`TouchedRes`) it also
  keeps HCR_EL2 (`Exit.exit_interrupt`, through `InvR`'s `TouchedRes → ReadyRes`);
* the fetch's own instruction abort (the fetch translation's `.fault` arm,
  `CardFetchAbortExit.el_ne0_fetchAbort_exit`): `el ∈ {1, 2}`, `ELR_ELx` = the PC, a synchronous
  vector slot, HCR_EL2 and the user registers kept, the EL0 views kept under the EL2&0 host,
  the saved SPSR from the entry's reads, and the routed level stated at the cycle start
  `seeReset p` (reviewer-2 MED-1);
* the residual case for V3a-1b: an LDP word (0, 1, 12, 15) whose fetch bytes are EL0-fetchable but
  whose 16 load bytes are not all EL0-readable (`¬ TouchedRes`). V3a-1b classifies it as the
  LDP's data abort (irqwitness V2g). Until V3a-1b discharges (C), this theorem does NOT close the
  card's exit: a consumer must not cite it as a full classification (reviewer-2).

The split is `S3HypFullG.tr` at the cycle start: every fetch translation alternative faults, or
every one is mapped (`CardFetchOk.fetch_mapped_of_allOk`: the 4 fetch bytes are EL0-fetchable,
which is all of `TouchedRes` at a register word). No hypothesis beyond `card_exit_hcr`'s, with
`InvR` in place of `Inv`.
-/
open IsaWitness.Release.Export.CardExitHcr (RouteQuiet)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG
open IsaWitness.Release.Export.CardExitHcr IsaWitness.Std.Exception IsaWitness.Std.Release
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitR
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Programs.Signer.Function.Card.LessThanBit.Progress

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
variable [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
variable
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
variable
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]

/-- At a register word (not 0, 1, 12, 15), `TouchedRes` is its fetch half. -/
private theorem touchedRes_reg {k : Nat} {u : State}
    (hk : ¬ (k = 0 ∨ k = 1 ∨ k = 12 ∨ k = 15))
    (hb : ∀ i < 4, (Translate.el0FetchPA? u (u.regs._PC + BitVec.ofNat 64 i)).isSome) :
    TouchedRes k u := by
  refine ⟨hb, ?_⟩
  split <;> simp_all

/-- **D2376 V3a-1: exit classification over touched-byte residency.** At body index `k` under
`InvR` and `RouteQuiet` at `seeReset p`, a model cycle from `seeReset p` ending above EL0 is an
interrupt entry (keeping HCR_EL2 where the touched bytes are resident), the fetch's own
instruction abort, or (residual for V3a-1b) an LDP word with fetchable code but non-resident
load bytes. -/
theorem card_exit_irq_or_abort (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) (k : Nat) (hk : k < 35) (p t : State)
    (hinv : InvR I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k p)
    (hroute : RouteQuiet (seeReset p).regs)
    (hc : (__TopLevel (real := real) () : SailM Unit) (seeReset p) = .ok () t)
    (hel : t.regs.PSTATE.EL ≠ 0#2) :
    (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls (seeReset p) t ∧
      (TouchedRes k (seeReset p) →
        Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs)) ∨
    (∃ (el : BitVec 2), (el = 1#2 ∨ el = 2#2) ∧ t.regs.PSTATE.EL = el ∧
      t.regs.bank_BitVec_64 (elrOf el) = (seeReset p).regs._PC ∧
      t.regs._PC.extractLsb' 7 2 = 0#2 ∧
      Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs ∧
      projRegs t = projRegs (seeReset p) ∧
      (Translate.runVal (TranslationRegime EL0) (seeReset p) = some .Regime_EL20 →
        ∀ x, Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset p) x ∧
          Translate.el0FetchPA? t x = Translate.el0FetchPA? (seeReset p) x) ∧
      ∃ (q0 : State) (q : EntryQ) (d : EntryDraws) (rec : ExceptionRecord),
        q.Reads el rec 0 q0 ∧ t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
        q0.regs.PSTATE.BTYPE = (seeReset p).regs.PSTATE.BTYPE ∧
        q0.regs.PSTATE.nRW = (seeReset p).regs.PSTATE.nRW ∧
        q0.regs.FeatureImpl = (seeReset p).regs.FeatureImpl ∧
        el = IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled q0).1
          ((Register.HCR_EL2.get (seeReset p).regs).getLsbD 27) false ∧
        el = IsaWitness.Std.Exception.abortTarget
          (IsaWitness.Std.Regime.el2Enabled (seeReset p)).1
          ((Register.HCR_EL2.get (seeReset p).regs).getLsbD 27) false) ∨
    ((k = 0 ∨ k = 1 ∨ k = 12 ∨ k = 15) ∧
      (∀ i < 4, (Translate.el0FetchPA? (seeReset p)
        ((seeReset p).regs._PC + BitVec.ofNat 64 i)).isSome) ∧
      ¬ TouchedRes k (seeReset p)) := by
  obtain ⟨-, hsys, hres⟩ := hinv
  obtain ⟨c0, acc, H, hcs, hwr, hrs, hfw, -, -, -, -, hal, -, -, -⟩ := id hsys
  -- the interrupt route wherever the touched bytes are resident
  have hready : TouchedRes k (seeReset p) →
      ∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls (seeReset p) t ∧
        Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs := fun hT =>
    Exit.exit_interrupt I hI inv a0 a1 a2 a3 b0 b1 b2 b3 hS4 k hk p t
      ((ready_iff I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset p)).2
        ⟨hsys, hres hT⟩) hroute hc hel
  rcases H.tr with ⟨-, -, allOk⟩ | ⟨kk, lvl, -, -, allFault⟩
  · -- every fetch alternative mapped: the 4 fetch bytes are EL0-fetchable
    obtain ⟨-, -, -, -, hb⟩ :=
      IsaWitness.Release.Export.CardFetchOk.fetch_mapped_of_allOk (H := H) (hal := hal)
        (allOk := allOk)
    by_cases hT : TouchedRes k (seeReset p)
    · obtain ⟨cls, hcls, hout, hhcr⟩ := hready hT
      exact .inl ⟨cls, hcls, hout, fun _ => hhcr⟩
    · by_cases hL : (k = 0 ∨ k = 1 ∨ k = 12 ∨ k = 15)
      · exact .inr (.inr ⟨hL, hb, hT⟩)
      · exact absurd (touchedRes_reg hL hb) hT
  · -- every fetch alternative faults: an interrupt or the fetch's own abort (V2f)
    rcases IsaWitness.Release.Export.CardFetchAbortExit.el_ne0_fetchAbort_exit (H := H)
        (hCfg := hcs) (wr := hwr) (hS := hrs) (hal := hal) (hall := ⟨kk, lvl, allFault⟩)
        (hrun := hc) (hel := hel) with ⟨cls, hcls, hout⟩ | habort
    · exact .inl ⟨cls, hcls, hout, fun hT => (hready hT).choose_spec.2.2⟩
    · exact .inr (.inl habort)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitR
