/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
/-!
# `Release.Export.LineCert.Next`: the next word's facts of any line (`hN` of `line_run`)

the example’s `next_of_view` with the card-specific parts as parameters. `WordStatic w`: the static
facts of a word (classified to an inventoried form, the word exclusions, re-decode inventoried, no
LS64 form at any SEE), decided per word at instance time. `nextWordFacts_of`: from `Ready k`, one
user cycle with PC + 4, the next word's static facts, the view's code bytes at the new PC, bit 55
of the PC kept and the next fetch walk backed, the `NextWordFacts` of word `k + 1` at the new
state.
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release

namespace CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The static facts of a line word (decided per word): classified to a form of the full
inventory, no LDXP-overlap / IMPDEF system / ESB word, `WordOK357S`, every SEE re-decode in the
full inventory, and no LS64 form either way. -/
def WordStatic (w : BitVec 32) : Prop :=
  (∃ k, classifyForm w = some k ∧ (IsaWitness.Release.Export.FormInventory.fullInventory k).isSome) ∧
  LdxpOverlap128Word w = false ∧ ImpDefSysWord w = false ∧ EsbWord w = false ∧
  WordOK357S w ∧
  (∀ f0 f, classifyForm w = some f0 → classifyFormAbove f0.seeIndex w = some f →
    (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome = true) ∧
  (∀ f, classifyForm w = some f → f ∉ ls64Forms) ∧
  (∀ see f, classifyFormAbove see w = some f → f ∉ ls64Forms)

section Next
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
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

/-- **The next word's facts** across one user cycle of a line. -/
theorem nextWordFacts_of
    (hinv : ∀ f, f ∉ ls64Forms →
      (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome → (inv f).isSome)
    (k : Nat) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hc : UserCycle real inv s t) (hp : t.regs._PC = s.regs._PC + 4#64)
    (hst : WordStatic (words (k + 1))) {e0 e1 e2 e3 : BitVec 8}
    (hw : codeWord e0 e1 e2 e3 = words (k + 1))
    (hrange : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55)
    (hcode : IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset t) (seeReset t).regs._PC
      e0 e1 e2 e3)
    (hdesc : ∀ c, Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c →
        ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t)) fetchAccess
          (seeReset t).regs._PC).reads, ∀ i < 8,
          ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false) :
    NextWordFacts inv (seeReset t) e0 e1 e2 e3 := by
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv words Site k s hR
  have hIn : Translate.InScope (seeReset s) (seeReset s).regs._PC acc c := by
    cases B.H.tr <;> assumption
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hal0, -, hoaR, -⟩ := hR
  obtain ⟨hcls, hl, hi, he, h3, hr, hn1, hn2⟩ := hst
  rw [← hw] at hcls hl hi he h3 hr hn1 hn2
  have hcfg := hcfg_next B (formAvoidsOkPL_append_left hav) hc (hoaR c hIn.cfg) hrange
    (hdesc c hIn.cfg)
  obtain ⟨f, h1, h2⟩ := hcls
  refine ⟨hcfg, ?_, hcode, ⟨f, h1, hinv f (hn1 f h1) h2⟩, hl, hi, he, h3,
    fun f0 g a b => hinv g (hn2 _ g b) (hr f0 g a b)⟩
  have e1 : (seeReset t).regs._PC = t.regs._PC := rfl
  have e2 : (seeReset s).regs._PC = s.regs._PC := rfl
  rw [e2] at hal0
  rw [e1, hp, BitVec.toNat_add]
  have : (4#64).toNat = 4 := rfl
  rw [this]
  omega

end Next
end CertiFFI.Card.Rules.Release.Export.LineCert
