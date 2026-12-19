/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3Fin
public import CertiFFI.Card.Bridge.Release.TwoRun.CyclePubOK

/-!
# `CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3Pub`: the public-set facts of the `N = 1` witness (T6 (3))

Over `pubX = CT0LdpCard.pubW ++ CT0T6.ctlReads`: `CyclePubOK` of the decode label's and of the
end label's public sets (the end label drops the LDP's two destination registers), `PC` public,
the control reads public in both, and `hdecW`/`hwalkW`'s side conditions (`cyclePubP`'s non-GPR
locations and `InGuardedPage` in `pubX`). Decided on the concrete lists. Not a CT0 claim.
-/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
open IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6Witness (EW)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

theorem hpubX : CyclePubOK DX.lab.pub := by
  show CyclePubOK pubX
  constructor <;> decide +kernel

theorem hpcPubX : Loc.field ._PC ∈ DX.lab.pub := by
  show Loc.field ._PC ∈ pubX
  decide +kernel

theorem hpubRX : ∀ l ∈ CT0T6.ctlReads, l ∈ DX.lab.pub := fun _ hl =>
  List.mem_append_right _ hl

theorem hpubLX : CyclePubOK (EW pubX pubMemX).lab.pub := by
  constructor <;> decide +kernel

theorem hpubRLX : ∀ l ∈ CT0T6.ctlReads, l ∈ (EW pubX pubMemX).lab.pub := by
  decide +kernel

theorem hsubPX : ∀ l ∈ IsaWitness.Release.TwoRun.cyclePubP, (∀ i, l ≠ .gpr i) → l ∈ pubX :=
  fun _ hl _ => List.mem_append_left _ (List.mem_append_left _ hl)

theorem higpX : Loc.bBool .InGuardedPage ∈ pubX := by
  decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3
