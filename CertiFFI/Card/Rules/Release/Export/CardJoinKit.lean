/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardExit
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import IsaWitness.ModelIface.Step.Export.InterruptView
/-!
# IsaWitness.Release.Export.CardJoinKit

Kit adapters for the example join (l6-prove), so the join cites card-interface facts only:
- `userCycle_of_run`: a card cycle start's model cycle that ends at EL0 is a `UserCycle` (S3's
  classified cycle; a no-target SEE retry is refuted from a non-raising word).
- `host_of_rebuildAgree`: agreement on the rebuild locations keeps the EL0 translation regime (where
  `cfgAt` is defined), `HCR_EL2` and `SCR_EL3`.
- `formAvoidsOkPL_append_drop`: an avoid obligation over `ls ++ ls'` gives it over `ls`.
-/

@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.CardJoinKit
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.UserView IsaWitness.ModelIface.Arch.S3Fetch
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.User.Entry
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardNoRetryG

section Cycle
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts] [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {c : Translate.Cfg} {acc : AccessDescriptor}

omit [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] in
/-- **`hUser` core.** From a card cycle start `seeReset p` (S3's hypotheses, the fetched word
`w0`, non-raising), a model cycle that ends at EL0 is a `UserCycle`. -/
theorem userCycle_of_run {p t : State}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv (seeReset p) c acc)
    (hCfg : CfgScope (seeReset p)) (wr : WitnessedRetry inv (seeReset p) c acc)
    (hS : S3RunScope real @LandScopeQ357S inv (seeReset p)) (w0 : BitVec 32)
    (hw : fetchWord? (seeReset p) (seeReset p).regs._PC = some w0) (sc : FetchScopeF (seeReset p))
    (hnr : NonRaiserWord w0 = true)
    (hrun : (__TopLevel (real := real) () : SailM Unit) (seeReset p) = .ok () t)
    (hel : t.regs.PSTATE.EL = 0#2) : UserCycle real inv p t := by
  have hw0 : ∀ sF sX drawn w, ReachExec (seeReset p) sF sX drawn w → w = w0 := by
    rintro sF sX drawn w ⟨s4, hRF, hF, -⟩
    obtain ⟨sF', h⟩ := IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hRF hw sc
    rw [h] at hF
    cases hF
    rfl
  obtain ⟨-, t', htop, hout, -⟩ := s3ClassifiedScopedV2_proved
    (canon := IsaWitness.Forms.Export.Inventory.canon I hI) real inv (seeReset p) c acc H hCfg wr hS
  rw [htop] at hrun
  cases hrun
  rcases hout with hco | hnt
  · exact (el0_iff_userCycle htop hco).2 hel
  · exact absurd hnt (not_noTargetRetryG I hI H.invCanon (fun sF sX drawn w f reach hf =>
      nonRaiser_of_word hnr f (hw0 sF sX drawn w reach ▸ hf)))

end Cycle

section Host
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg IsaWitness.Std.Translate

/-- **Host configuration kept.** Agreement on the rebuild locations (a body cycle's `next_agree`)
keeps the translation-control locations (`tc_sub`), hence `HCR_EL2`, `SCR_EL3` and, where the EL0
configuration is defined at `s`, the EL0 translation regime (`regime_of_tc`). -/
theorem host_of_rebuildAgree [IsaWitness.ModelIface.Step.StepFacts] {s s' : State}
    {va : BitVec 64} {c : Translate.Cfg} (h : Translate.cfgAt s va = some c)
    (hag : Agree rebuildLocs s.regs s'.regs) :
    runVal (TranslationRegime EL0) s' = runVal (TranslationRegime EL0) s ∧
      s'.regs.bank_BitVec_64 .HCR_EL2 = s.regs.bank_BitVec_64 .HCR_EL2 ∧
      s'.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3 := by
  have htc : Agree ArchFacts.translationControlLocs s.regs s'.regs :=
    fun l hl => hag l (tc_sub l hl)
  have hget : ∀ r : ArmFull.Bank_BitVec_64, Loc.bBitVec_64 r ∈ ArchFacts.translationControlLocs →
      s'.regs.bank_BitVec_64 r = s.regs.bank_BitVec_64 r := by
    intro r hr
    have e := congrArg (fun q : ArmFull.Regs => q.bank_BitVec_64 r) (htc _ hr)
    simp [Loc.copy] at e
    exact e.symm
  exact ⟨IsaWitness.Std.Leak.AtEL.Irq.regime_of_tc h htc,
    hget .HCR_EL2 (by simp [ArchFacts.translationControlLocs]),
    hget .SCR_EL3 (by simp [ArchFacts.translationControlLocs])⟩

/-- Dropping locations from an avoid obligation. -/
theorem formAvoidsOkPL_append_drop {S : ∀ {α : Type}, State → Call α → Prop}
    {P : State → Prop} {inv : InventoryWitnesses} {ls ls' : List Loc} {w : BitVec 32}
    (h : FormAvoidsOkPL S P inv (ls ++ ls') w) : FormAvoidsOkPL S P inv ls w :=
  formAvoidsOkPL_locs_anti (fun _ hl => List.mem_append_left _ hl) h

end Host

end CertiFFI.Card.Rules.Release.Export.CardJoinKit
