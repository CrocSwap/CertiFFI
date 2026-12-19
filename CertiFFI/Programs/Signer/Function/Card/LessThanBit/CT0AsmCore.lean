/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmWords
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryImage
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6

/-! # `LessThanBit.CT0AsmCore`: `ct0V_of_words`'s `hcore` and `hend` at the card's labels

`hcore`: the decode label `ltbD k` gives `CT0T6.WordCore (words k)`: the code word at `PC` from
`CodeImage` (`codeWord_cb`), the debug/user/feature facts from `LtbCoreM`, `NonSecureCycle` from
`ReadyCfg`, and `ReadDescDisjoint` from `ltbD` itself. `hend`: the end label `ltbESN k` gives
`CT0T6.EndCore`. -/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmWords
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmCore
set_option autoImplicit false

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)

/-- Every word kind's start-label `I` part contains `ltbIX k`. -/
theorem kindI_ix {k : Nat} {s : State} (h : kindI base pa pb sec r0 k s) :
    ltbIX base pa pb sec r0 k s := by
  unfold kindI at h
  split at h
  · rename_i e; subst e; exact h.1
  split at h
  · rename_i e; subst e; exact h.1
  split at h
  · rename_i e; subst e; exact h.1
  split at h
  · rename_i e; subst e; exact h.1
  split at h
  · rename_i e; subst e; exact h.1
  exact h

/-- **`hcore`** at the card's decode labels. -/
theorem ltbD_core : ∀ k, k < 35 → ∀ s, (ltbD base pa pb sec r0 k).sinv s →
    CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.WordCore (words k) s := by
  intro k hk s h
  have hX := kindI_ix base pa pb sec r0 h.1.1
  obtain ⟨⟨⟨hcode, -, -, -, hoff, huser, hnmi, hqp, htme, hbtt, hed, hprof, hicnt, hemu⟩, -⟩,
    -, -, hns⟩ := hX
  exact ⟨⟨cb k 0, cb k 1, cb k 2, cb k 3, by rw [h.1.2.1]; exact hcode k hk,
      codeWord_cb k hk⟩,
    hoff, huser, hnmi, hqp, htme, hbtt, hed, hicnt, hemu, hns, hprof.1, h.2.1⟩

/-- **`hend`** at the card's decode end labels. -/
theorem ltbESN_end : ∀ k, k < 35 → ∀ s, (ltbESN base pa pb sec r0 k).sinv s →
    CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.EndCore s := by
  intro k _ s h
  obtain ⟨⟨-, -, -, -, hoff, huser, -, -, -, -, -, -, hicnt, -⟩, hns⟩ := h
  exact ⟨hoff, huser, hicnt, hns⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmCore
