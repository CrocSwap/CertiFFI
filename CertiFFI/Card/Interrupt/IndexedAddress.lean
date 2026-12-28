/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.AccessProgram
public import CertiFFI.Card.Walk.OpStepLoadReg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.LdrRegOff

/-! The address of a register-offset access, once from the machine registers and
once from the register file and stack pointer that the recorded step names. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.Forms.AddSubExtend (kind)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.KitLdpPost (baseVal)
set_option autoImplicit false

variable {r q : Regs} {rn rm : BitVec 5}

theorem indexedAddress {opt : BitVec 3} {sh : Nat}
    (g : r.gpr = q.gpr) (s : r.SP_EL0 = q.SP_EL0) :
    baseVal rn r + (SingleMode.reg rm (kind opt) sh).offset r =
      baseOf q.gpr q.SP_EL0 rn + regOffsetG rm opt sh q.gpr := by
  rw [← g,← s]
  rfl

/-- An unshifted 64-bit index is the index register itself. -/
theorem indexedAddressPlain (g : r.gpr = q.gpr) (s : r.SP_EL0 = q.SP_EL0) :
    baseVal rn r + (SingleMode.reg rm (kind 3#3) 0).offset r =
      baseOf q.gpr q.SP_EL0 rn + IsaWitness.Release.Export.KitL1.rd64G rm q.gpr := by
  rw [← g,← s]
  exact congrArg (baseVal rn r + ·) (CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg.regOff_lsl0 rm r)

end CertiFFI.Card.Interrupt
end
