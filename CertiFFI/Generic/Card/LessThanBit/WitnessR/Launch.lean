/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.Witness
public import IsaWitness.Release.Export.LtbSealWitnessR2Chip
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.View
/-!
# CertiFFI.Generic.Card.LessThanBit.WitnessR.Launch

`sAt pc`: the launch state with no EL0 memory, split from `WitnessR` (Doug D2451: every module
under C-time 60 s; names and namespace `WitnessR` unchanged). See `WitnessR` for the description.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.LessThanBit.WitnessR
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
open OSWitness.Machine OSWitness.Contract OSWitness.Standard
open IsaWitness.Release.Export
open CertiFFI.Generic.Card.LessThanBit

/-! ## A launch state with no EL0 memory -/


/-- The launch registers: every GPR, vector and FP control/status register 0, `SP_EL0 = 0`, PC
`pc`, EL0, AArch64, `SSBS = 1`. -/
def regsL (pc : BitVec 64) : ArmFull.Regs :=
  { (default : ArmFull.Regs) with
    gpr := Vector.replicate 31 0#64
    _Z := Vector.replicate 32 0#2048
    FPCR := 0#64
    FPSR := 0#64
    SP_EL0 := 0#64
    _PC := pc
    bank_BitVec_64 := fun _ => 0#64
    PSTATE := { (default : ArmFull.Regs).PSTATE with
      EL := 0#2, nRW := 0#1, SS := 0#1, BTYPE := 0#2, DIT := 0#1, SSBS := 1#1,
      N := 0#1, Z := 0#1, C := 0#1, V := 0#1 } }

/-- A launch state with no memory and stage-1 translation off at EL0, PC `pc`. -/
def sAt (pc : BitVec 64) : State := { (default : State) with regs := regsL pc }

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

end CertiFFI.Generic.Card.LessThanBit.WitnessR
