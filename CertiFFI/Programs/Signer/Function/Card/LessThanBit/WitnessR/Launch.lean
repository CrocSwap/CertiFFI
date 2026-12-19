/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR.LaunchState
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2Chip
public import CertiFFI.Card.Bridge.Arch.Interface.Translate.Equiv
public import CertiFFI.Card.Bridge.Arch.Interface.Translate.View
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR.Launch

`sAt pc`: the launch state with no EL0 memory, split from `WitnessR` (Doug D2451: every module
under C-time 60 s; names and namespace `WitnessR` unchanged). See `WitnessR` for the description.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
open OSWitness.Machine OSWitness.Contract OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit

/-! ## A launch state with no EL0 memory -/

section Empty
open IsaWitness.Std.Translate Sail ArmFull ArmFull.Functions
set_option maxRecDepth 20000

private theorem readfree (pc va : BitVec 64) :
    el0ReadByte? (sAt pc) va = el0ReadByte? (sAt 0#64) va := by
  unfold sAt regsL; rfl

/-- **The user memory at `sAt pc` is empty** (by evaluation: no EL0 translation configuration). -/
theorem el0Read_none (pc va : BitVec 64) : el0ReadByte? (sAt pc) va = none := by
  rw [readfree]; exact (rfl : el0ReadByte? (sAt 0#64) va = none)

end Empty

theorem el_sAt (pc : BitVec 64) : (sAt pc).regs.PSTATE.EL = 0#2 := rfl

theorem pc_sAt (pc : BitVec 64) : (sAt pc).regs._PC = pc := rfl

/-- The user view at `sAt pc` has no memory. -/
theorem userMem_sAt (pc va : BitVec 64) : (userSide (sAt pc)).mem va = none :=
  el0Read_none pc va

/-- The user registers at `sAt pc` are those at `sAt 0` with PC `pc`. -/
private theorem userRegs_sAt (pc : BitVec 64) :
    userRegs (sAt pc) = { userRegs (sAt 0#64) with pc := pc } := rfl

theorem launchRegs_sAt (pc : BitVec 64) :
    OSWitness.Linux.LaunchRegs (userRegs (sAt pc))
      (OSWitness.Standard.V1LaunchK.launchAuxv (userRegs (sAt pc)).pc) := by
  have h0 : OSWitness.Linux.LaunchRegs (userRegs (sAt 0#64))
      (OSWitness.Standard.V1LaunchK.launchAuxv (userRegs (sAt 0#64)).pc) :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      fun _ => OSWitness.Standard.V1LaunchK.launchAuxv_entry _⟩
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, -⟩ := h0
  rw [userRegs_sAt]
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l,
    fun _ => OSWitness.Standard.V1LaunchK.launchAuxv_entry _⟩

theorem resumeBase_sAt (pc : BitVec 64) : ResumeBase (sAt pc) := ⟨rfl, rfl, rfl⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
