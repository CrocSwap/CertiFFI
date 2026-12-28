/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.D2049.SvebKit
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
/-!
# IsaWitness.Release.Export.D2049.SvebKit: D2049 joint witnesses (Doug D2189), batch 1

Each `w_<claim>` is the joint non-vacuity witness of one card-interface claim (baseline Priority 1):
its type is the checker's generated `∃ (data binders), H1 ∧ ... ∧ Hn` for that claim, inhabited at
explicit values. Registered in `tools/d2049-witnesses.tsv`.
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.SvebM1b.U
namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit
set_option autoImplicit false

theorem w_idx_of : ∃ (_ : BitVec 64) (n k : Nat), 4 * n < 2 ^ 64 ∧ k < n :=
  ⟨0#64, 1, 0, by decide, by decide⟩

theorem w_castWidth_toNat : ∃ (n m : Nat) (_ : BitVec n), n = m :=
  ⟨0, 0, 0#0, rfl⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit
