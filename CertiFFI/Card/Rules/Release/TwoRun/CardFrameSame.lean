/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CoreFrame

/-! # `Release.TwoRun.CardFrameSame`: `Debug.Off` and `UserCtx` under unchanged registers/memory

The choice-occurrence update of a step (`SInvOccIndep`) changes neither registers, memory, tags
nor events: `debugOff_same` and `userCtx_same` carry the two state-level readiness facts across
it (and across any other such change). -/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
set_option autoImplicit false

theorem debugOff_same {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (ht : t.tags = s.tags) (he : t.events = s.events) (h : Debug.Off s) : Debug.Off t :=
  have ans : ∀ {α : Type} {q : SailM α} {v : α}, Debug.Answers q s v → Debug.Answers q t v :=
    fun h u hu => h u ⟨hu.1.trans hr, hu.2.1.trans hm, hu.2.2.1.trans ht, hu.2.2.2.trans he⟩
  ⟨hr ▸ h.mdscr,
   ⟨let ⟨w, ha, h1, h2, h3⟩ := h.noHalt.edscr
    ⟨w, ans ha, h1, h2, h3⟩, ans h.noHalt.edeccr, hr ▸ h.noHalt.edecr⟩,
   ans h.speOff, hr ▸ h.speIdle, hr ▸ ans h.brbeOff⟩

theorem userCtx_same {s t : State} (hr : t.regs = s.regs) (h : Debug.UserCtx s) :
    Debug.UserCtx t := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨hr ▸ a, hr ▸ b, hr ▸ c, hr ▸ d, hr ▸ e, hr ▸ f⟩

end CertiFFI.Card.Rules.Release.TwoRun
