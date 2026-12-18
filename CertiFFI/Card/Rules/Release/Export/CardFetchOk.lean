/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardExit
public import CertiFFI.Card.Execution.Release.Export.ActualFetch
public import CertiFFI.Card.Execution.Release.Export.FetchFaultAt
public import IsaWitness.Cycle.Export.S3
/-!
# IsaWitness.Release.Export.CardFetchOk

D2376 V2f-4 (for the card's step over touched-byte residency, sve-b V3a-3): a card cycle at a
4-aligned PC that ends at EL0 fetched its word. The fetch translation is not the `.fault` arm
(a faulting fetch ends above EL0: S3's classification, the abort arm of `CardFetchAbort`), so it is
the `.mapped` arm: the word at the PC is EL0-fetchable (`fetchWord?`, and `el0FetchPA?` at each of
its four bytes), and the actual `__FetchInstr` at the cycle start returns it.
-/

@[expose] public section
open CertiFFI.Card.Execution.Release.Export.FetchFaultAt
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.CardFetchOk
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.ModelIface.Arch.S3Fetch
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.User.Entry
open CertiFFI.Card.Execution.Release.Export.ActualEntry CertiFFI.Card.Execution.Release.Export.FetchFaultAt

private theorem ne0 {t : State} {el : BitVec 2} (h : el = 1#2 ∨ el = 2#2 ∨ el = 3#2)
    (ht : t.regs.PSTATE.EL = el) : t.regs.PSTATE.EL ≠ 0#2 := by
  rcases h with rfl | rfl | rfl <;> rw [ht] <;> decide

section fetchMapped
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  {inv : InventoryWitnesses} {u : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- The fetch translation's all-alternatives-succeed premise at `u`'s PC (the `mapped` arm of
`FetchTranslationOutcome`). -/
abbrev FetchAllOk (u : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop :=
  ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
      u.regs._PC).alts,
    ∃ pa a g p, alt.outcome = .ok pa a g p ∧
      (∀ i < 4, Translate.isMMIO (pa + i) = false) ∧ pa + 4 < 2 ^ 56 ∧
      (∀ i < 4, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome)

/-- **D2376 V3a-1 (sve-b).** At a 4-aligned PC whose fetch translation succeeds on every
alternative, the word `w` at the PC is EL0-fetchable, each of its four bytes has an EL0 fetch
translation, and the actual fetch at the cycle start returns `w`. No run or exit level is needed. -/
theorem fetch_mapped_of_allOk
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hal : u.regs._PC.toNat % 4 = 0) (allOk : FetchAllOk u c acc) :
    ∃ (w : BitVec 32) (sF : State), fetchWord? u u.regs._PC = some w ∧
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok (.__A64, w) sF ∧
      ∀ i < 4, (Translate.el0FetchPA? u (u.regs._PC + BitVec.ofNat 64 i)).isSome := by
  have hIn : Translate.InScope u u.regs._PC acc c := by cases H.tr <;> assumption
  have hfa : Translate.accessOf acc true = fetchAccess :=
    IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access H.hacc
  have scope0 : FetchScopeF u :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.ready.cfg.debugOff.mdscr.1,
     ⟨acc, c, H.hacc, hIn⟩⟩
  have hlen := IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt c (Translate.memOf u)
    (Translate.accessOf acc true) u.regs._PC H.noResidual
  obtain ⟨alt, halt⟩ : ∃ alt,
      (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
        u.regs._PC).alts = [alt] := by
    cases hx : (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
        u.regs._PC).alts with
    | nil => rw [hx] at hlen; cases hlen
    | cons x l =>
      cases l with
      | nil => exact ⟨x, rfl⟩
      | cons y l => rw [hx] at hlen; simp at hlen
  have hmem' : alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
      u.regs._PC).alts := by
    rw [halt]; simp
  obtain ⟨pa, a, g, p, hok, hmmio, -, hbacked⟩ := allOk alt hmem'
  have hokRes : Translate.okResult (Translate.translate c (Translate.memOf u) fetchAccess
      u.regs._PC) = some (pa, alt.update) := by
    rw [← hfa]; unfold Translate.okResult; rw [halt]
    rcases alt with ⟨o, up⟩; simp only at hok; subst hok; rfl
  have hw := IsaWitness.ModelIface.Arch.S3Fetch.Facts.fetchWord_readWordLE u _ c pa alt.update
    hIn.cfg hal hokRes hmmio hbacked
  obtain ⟨sF, hrun0⟩ :=
    IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped u scope0 _ hw
  refine ⟨_, sF, hw, hrun0, fun i hi => ?_⟩
  obtain ⟨hci, hoki⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts.fetchWord_translateLane u _ c
      hIn.cfg hal pa alt.update hokRes i hi
  simp only [Translate.el0FetchPA?, hci]
  change (Option.bind (Translate.okResult (Translate.translate c (Translate.memOf u) fetchAccess
    (u.regs._PC + BitVec.ofNat 64 i))) _).isSome = true
  rw [hoki]; rfl

end fetchMapped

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
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {u : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- **D2376 V2f-4.** A card cycle at a 4-aligned PC that ends at EL0 had a mapped fetch: its
fetch translation is not the `.fault` arm (a faulting fetch ends above EL0: S3's classification,
the abort arm of `CardFetchAbort`). -/
theorem allOk_of_el0
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u)
    (hal : u.regs._PC.toNat % 4 = 0)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel0 : s'.regs.PSTATE.EL = 0#2) : FetchAllOk u c acc := by
  rcases H.tr with ⟨-, -, allOk⟩ | ⟨k, lvl, -, -, allFault⟩
  · exact allOk
  · exfalso
    have hall : ∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc true) u.regs._PC).alts, alt.outcome = .fault k lvl :=
      ⟨k, lvl, allFault⟩
    have noExec : ∀ sF sX drawn w, ¬ ReachExec u sF sX drawn w := by
      rintro sF sX drawn w ⟨s4, hRF, hF, -⟩
      obtain ⟨_, hbad, -⟩ :=
        CertiFFI.Card.Execution.Release.Export.FetchFaultAt.fetchFault_at H hRF hal hall
      rw [hbad] at hF; cases hF
    obtain ⟨-, t, hrun', -, hexc, -⟩ :=
      IsaWitness.Export.S3.s3Classified (IsaWitness.Forms.Export.Inventory.canon I hI) real inv u c
        acc H hCfg wr hS
    have ht : s' = t := (EStateM.Result.ok.inj (hrun.symm.trans hrun')).2
    subst ht
    obtain ⟨cls, hce, -⟩ := hexc hall
    refine absurd hel0 ?_
    rcases hce with ⟨-, el, rec, ret, off, hel, -, ht, -⟩ | hs
    · exact ne0 hel ht
    · cases hs with
      | fetch _ s4 tE drawn _ _ hout hend =>
        obtain ⟨el, rec, ret, off, hel, -, ht, -⟩ := hout
        rw [hend.2.1.elPreserved]
        exact ne0 hel ht
      | taken _ sF sX _ _ drawn w _ _ hexec _ _ _ _ => exact absurd hexec (noExec sF sX drawn w)
      | undefined sF sX _ _ drawn w _ _ _ hexec _ _ _ _ _ =>
        exact absurd hexec (noExec sF sX drawn w)

/-- **D2376 V2f-4.** A card cycle at a 4-aligned PC that ends at EL0 fetched its word: the word
`w` at the PC is EL0-fetchable, each of its four bytes has an EL0 fetch translation, and the
actual fetch at the cycle start returns `w`. -/
theorem el0_fetch_ok
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u)
    (hal : u.regs._PC.toNat % 4 = 0)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel0 : s'.regs.PSTATE.EL = 0#2) :
    ∃ (w : BitVec 32) (sF : State), fetchWord? u u.regs._PC = some w ∧
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok (.__A64, w) sF ∧
      ∀ i < 4, (Translate.el0FetchPA? u (u.regs._PC + BitVec.ofNat 64 i)).isSome :=
  fetch_mapped_of_allOk I hI H hal (allOk_of_el0 I hI H hCfg wr hS hal hrun hel0)

end CertiFFI.Card.Rules.Release.Export.CardFetchOk
end
