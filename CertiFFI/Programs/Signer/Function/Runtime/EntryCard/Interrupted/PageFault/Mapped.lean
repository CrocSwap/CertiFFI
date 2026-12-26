/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageFault.Twin
public import CertiFFI.Card.Entry.InterruptedTwinMapped

/-! The comparator's start has an absent page and satisfies the scoped
page and storage assumptions with the original kernel record. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault.Twin
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open OSWitness.Machine OSWitness.Linux OSWitness.Contract
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxRecDepth 40000

/-- At a removed byte kernelE stores the old value seen at sC. At
every other byte the original kernel's store is empty. -/
theorem storedTag (v u : VA) (hv : TagClosed P v) (hu : TagClosed P u) (tag : TagAlias v u) :
    kernelE.stored v = kernelE.stored u := by
  have eq : untag v = untag u := tag
  have gone : Gone v ↔ Gone u := by unfold Gone vpn; rw [eq]
  by_cases removed : Gone v
  · obtain ⟨x, a, others⟩ := byteSome hv
    have b := others u hu eq.symm
    change (if Gone v then space.content kernel (userSide sC) v else kernel.stored v) =
      (if Gone u then space.content kernel (userSide sC) u else kernel.stored u)
    rw [ite_eq_left removed, ite_eq_left (gone.mp removed)]
    change (userMem sC v <|> kernel.stored v) = (userMem sC u <|> kernel.stored u)
    rw [a, b]
    rfl
  · change (if Gone v then space.content kernel (userSide sC) v else kernel.stored v) =
      (if Gone u then space.content kernel (userSide sC) u else kernel.stored u)
    rw [ite_eq_right removed, ite_eq_right (mt gone.mpr removed)]
    rfl

theorem mappedStart :
    ∃ c : Cfg, PageWise P kernelE (granuleBits c.tgx) ∧ c.tbi = true ∧
      Mapped env P kernelE sE ∧ CodeImage env kernelE sE ∧
      AbsentStart env P kernelE c [codePage, 0x20010] sE := by
  obtain ⟨c, h⟩ := start
  have tbi : c.tbi = true := by
    obtain ⟨d, cfg, hc, _⟩ := lowConfig (bt := .comparator) (v := 0#64) (by decide)
    have eq := h.cfg.symm.trans ((cfgE _).trans cfg)
    cases eq
    exact hc.tbi
  have low : ∀ v, TagClosed P v → v.getLsbD 55 = false := by
    intro v hv
    obtain ⟨_, _, _, fine, _⟩ := plain hv
    exact bitLow fine
  obtain ⟨linux, maps, code⟩ := h.mappedExample low storedTag
  exact ⟨c, linux, tbi, maps, code, maps.absentTBI h.entry h.poised h.first h.cfg h.enabled h.base
    h.pages h.room linux tbi code⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault.Twin
end
