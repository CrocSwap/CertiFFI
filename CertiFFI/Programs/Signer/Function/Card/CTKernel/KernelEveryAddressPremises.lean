/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelEveryAddress
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelInputs
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Entry

/-! The conditions of `ctSignEveryAddress` on the start of a signing call hold together at the load
address 0xe19a13600000. The mathematical assumptions of that theorem are not part of this. The state is
built by hand. Its load address and stack range are those that Linux gave signer-v3 when we started it on
a GB10 on 24 December 2026, with random addresses on, and stopped it before its first instruction. No
execution from this state is claimed here. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Card.Interrupt.Entry (OnCore)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open OSWitness.Standard
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The layout of the example is the layout of the claim at the base 0xe19a13600000. -/
theorem highLayout :
    HighWitness.kernelLayout = KernelImage.layoutAt 0xe19a13600000#64 (by decide) := by
  have t : HighWitness.up (ProgramWitness.bias + Facts.ct.envelope) =
      0xe19a13600000#64 + BitVec.ofNat 64 Facts.ct.envelope := by decide +kernel
  have d : HighWitness.up (ProgramWitness.bias + Facts.ct.gTable) =
      0xe19a13600000#64 + BitVec.ofNat 64 Facts.ct.gTable := by decide +kernel
  unfold HighWitness.kernelLayout KernelImage.layoutAt
  congr

/-- The registers of the example at the call. -/
def highRegs : KernelInputs.Registers where
  sig65 := HighWitness.stk 0x1f240
  sk := HighWitness.stk 0x1f200
  msg := HighWitness.stk 0x1f220
  ndata := 0
  hasNdata := 0
  stackSlot := (0xffffcb600000 + 0x1f000) / 16 - 258
  returnSlot := (0xe19a13200000 + ProgramWitness.bias + Facts.postSealRootOff) / 4

theorem highArgs : KernelInputs.args highRegs = HighWitness.args := by
  have s : KernelInputs.stack highRegs.stackSlot = HighWitness.stk 0x1f000 := by decide +kernel
  have r : KernelInputs.link highRegs.returnSlot =
      HighWitness.up (ProgramWitness.bias + Facts.postSealRootOff) := by decide +kernel
  unfold KernelInputs.args HighWitness.args
  simp only [s,r]
  rfl

/-- All conditions of `ctSignEveryAddress` on the start of a signing call hold together on one state,
for the base 0xe19a13600000. -/
theorem ctSignEveryAddressPremises :
    ∃ r regs F, ∃ (sk msg : Fin 32 → UInt8) (nd : Option (Fin 32 → UInt8)), ∃ k s,
      (CtSignX (KernelImage.layoutAt 0xe19a13600000#64 (by decide)) (KernelInputs.args regs)
        KernelImage.image F (Sha.buffer 32 sk) (Sha.buffer 32 msg) (nd.map (Sha.buffer 32)) r k s ∧
        OnCore s) ∧
      EntryY.AccessOK (ctFullScope (KernelImage.layoutAt 0xe19a13600000#64 (by decide))
        (KernelInputs.args regs)) k s := by
  have h := HighWitness.entryConditions
  rw [highLayout,← highArgs] at h
  exact ⟨_,highRegs,_,_,_,none,_,_,⟨h.1,h.2.1⟩,h.2.2⟩

/-- The addresses in plain numbers: stack pointer, key, message, output, start of the function. -/
theorem highNumbers :
    HighWitness.args.sp0 = 0xffffcb61f000#64 ∧ HighWitness.args.sk = 0xffffcb61f200#64 ∧
    HighWitness.args.msg = 0xffffcb61f220#64 ∧ HighWitness.args.sig65 = 0xffffcb61f240#64 ∧
    HighWitness.kernelLayout.textBase =
      0xe19a13600000#64 + BitVec.ofNat 64 Facts.ct.envelope := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
