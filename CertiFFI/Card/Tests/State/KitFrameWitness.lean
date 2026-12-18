/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLoadFrame
public import CertiFFI.Card.Rules.Release.Export.KitStpW
public import CertiFFI.Card.Tests.State.W11.Ram

/-!
# Non-vacuity of the kit's register-level lemmas (Doug D2049 item 3, tier C)

One joint witness per distinct hypothesis set, at the concrete W11 start registers `W11.st.regs`:
* `spe_keep'` (reflexive, transitive, SPE-closed `P` with `P r q`): `P := fun _ _ => True`;
* `KitLdpPost.userKept_postRegs` (`Rn.toNat ≠ 31`): `Rn := 0`;
* `KitStp.stpData_le` / `stpDataW_le` (`bigEnd r = false`): W11's registers are little-endian.
The instr-level lemmas (`loadU_userV1R`, `ldpPost_extraR`, `ldpPost_userV1R`, the arms) are
witnessed with a concrete cycle (tier A).
-/

@[expose] public noncomputable section
open CertiFFI.Card.Tests.State.W11
namespace CertiFFI.Card.Rules.Release.Export.KitFrameWitness
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- `spe_keep'`'s hypotheses hold together. -/
theorem spe_keep'_witness :
    ∃ (P : Regs → Regs → Prop) (r q : Regs), (∀ y, P y y) ∧
      (∀ {a b c : Regs}, P a b → P b c → P a c) ∧
      (∀ y, P y (IsaWitness.Forms.Impl.LdstKit.speGPR y)) ∧ P r q :=
  ⟨fun _ _ => True, CertiFFI.Card.Tests.State.W11.st.regs, CertiFFI.Card.Tests.State.W11.st.regs,
    fun _ => trivial, fun _ _ => trivial, fun _ => trivial, trivial⟩

/-- `userKept_postRegs`'s side condition holds (a real base register). -/
theorem userKept_postRegs_witness : ∃ Rn : BitVec 5, Rn.toNat ≠ 31 := ⟨0#5, by decide⟩

/-- `stpData_le` / `stpDataW_le`'s side condition holds at the W11 registers. -/
theorem bigEnd_witness :
    IsaWitness.Forms.Impl.LdstKit.bigEnd CertiFFI.Card.Tests.State.W11.st.regs = false := by
  decide +kernel

end CertiFFI.Card.Rules.Release.Export.KitFrameWitness
