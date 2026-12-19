/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Code
/-!
# `DecRef.StaticSys`: `WordStatic` for a system-register READ word (D2309 C3)

`Push.wordStatic_of_ok` closes `WordStatic` by refuting both system-register cases of
`WordOK357S`, so it cannot take `mi_free`'s `mrs x9, tpidr_el0`. `wordStatic_of_okR` is its sibling
for a read word: the write case is refuted as before, and the read case is given by
`regFields357S w read357S` (the encoding is no IMPDEF register and not `PMXEVCNTR_EL0`), decided
per word.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option autoImplicit false

/-- The per-word checks of `Push.miscOk` without the system-read refutation. -/
noncomputable def miscOkR (w : BitVec 32) : Bool :=
  !LdxpOverlap128Word w && !ImpDefSysWord w && !EsbWord w && !SysTagZeroWord w &&
    !(w &&& 0xfff00000#32 == 0xd5100000#32) && ls64Forms.all (fun g => !matchesForm g w)

/-- **`WordStatic` for a system-register read word.** -/
theorem wordStatic_of_okR {w : BitVec 32} (h1 : Push.clsOk w = true) (h2 : miscOkR w = true)
    (hr : regFields357S w read357S) : LineCert.WordStatic w := by
  unfold Push.clsOk at h1
  split at h1
  · rename_i f hc
    simp only [Bool.and_eq_true] at h1
    simp only [miscOkR, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h2
    obtain ⟨⟨⟨⟨⟨hl, hi⟩, he⟩, hz⟩, hw⟩, hn⟩ := h2
    refine ⟨⟨f, hc, h1.1⟩, hl, hi, he, ⟨⟨hi, hl, hz⟩, fun _ => hr, fun e => ?_⟩,
      fun f0 g h0 hg => ?_, fun g h => ?_, fun see g h => ?_⟩
    · rw [e] at hw; simp at hw
    · rw [hc] at h0; cases h0
      have ha := h1.2
      simp only [hg, Option.all_some] at ha
      exact ha
    · intro hm
      have hmatch := List.find?_some h
      rw [show matchesForm g w = false by simpa using hn g hm] at hmatch
      cases hmatch
    · intro hm
      have hmatch := List.find?_some h
      rw [show matchesForm g w = false by simpa using hn g hm, Bool.and_false] at hmatch
      cases hmatch
  · cases h1

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
