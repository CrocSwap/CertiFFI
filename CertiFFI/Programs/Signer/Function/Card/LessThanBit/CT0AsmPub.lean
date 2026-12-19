/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6
public import CertiFFI.Card.Rules.Release.Export.CT0AluCard

/-! # `LessThanBit.CT0AsmPub`: `ct0V_of_words`'s public-set premises at the card's labels

Every label's public set is `ltbPub k`, a filter of `pubBound = cyclePubP ++ [InGuardedPage]`
keeping every non-`X` register: `CyclePubOK` by `CT0AluCard.cyclePubOK_filterP`, the bound by
the filter, `PC` and the control reads (`ctlReads`, no `X` register, all in `cyclePubP`) kept. -/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmPub
set_option autoImplicit false

theorem ltbPub_bound (k : Nat) :
    ∀ l ∈ ltbPub k, l ∈ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6.pubBound :=
  fun _ hl => (List.mem_filter.mp hl).1

theorem ltbPub_ok (k : Nat) : IsaWitness.Release.TwoRun.CyclePubOK (ltbPub k) :=
  CertiFFI.Card.Rules.Release.Export.CT0AluCard.cyclePubOK_filterP (ltbKeep k) (fun _ h => ltbKeep_of_ne h)

theorem ltbPub_pc (k : Nat) : Loc.field ._PC ∈ ltbPub k := CT0WAluX.pc_mem k

set_option maxRecDepth 100000 in
theorem ctl_cyc : ∀ l ∈ CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ctlReads,
    l ∈ IsaWitness.Release.TwoRun.cyclePubP := by decide

theorem ctl_nogpr : ∀ i : Fin 31, Loc.gpr i ∉ CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ctlReads := by
  decide

theorem ltbPub_ctl (k : Nat) : ∀ l ∈ CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ctlReads, l ∈ ltbPub k :=
  fun l hl => List.mem_filter.mpr ⟨List.mem_append_left _ (ctl_cyc l hl),
    ltbKeep_of_ne (fun i e => ctl_nogpr i (e ▸ hl))⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmPub
