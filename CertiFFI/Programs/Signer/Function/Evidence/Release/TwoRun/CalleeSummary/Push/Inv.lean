/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.InvEntry
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.InvRegs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.InvView
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Code
public import CertiFFI.Card.Rules.Release.Export.KitMem
public import CertiFFI.Card.Rules.Release.Export.KitPie
/-!
# `Release.TwoRun.CalleeSummary.Push.Inv`: the push fast path's trajectory (D2309 C1)

The fast path from an entry `Ent` (entry GPRs `g0`, `SP_EL0`, the object's `m_rc`, size and
capacity, and the entry EL0 byte view `V`), step by step (`idx`): the GPRs `gAt`, `SP_EL0`
`spAt`, the PC `pcAt` and the EL0 byte view `viewAt` at the start of trace step `k`.
-/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false

namespace Ent
variable (e : Ent)

/-- `wr`'s range is the footprint `InFootX va n`. -/
theorem lt_iff_inFoot {va x : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) :
    (x - va).toNat < n ↔ InFootX va n x := by
  constructor
  · intro h
    refine ⟨(x - va).toNat, h, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  · rintro ⟨j, hj, rfl⟩
    have : j < 2 ^ 64 := by omega
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    omega

end Ent
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
