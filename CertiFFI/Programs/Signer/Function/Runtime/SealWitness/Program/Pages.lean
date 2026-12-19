/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Bytes

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

def pageCheck (lo size : Nat) (w x : Bool) : Bool :=
  (List.range ((lo + size + 4095) / 4096 - lo / 4096)).all fun i =>
    pageClass ((lo / 4096 + i) * 4096) == some (w,x)

theorem pageCheck_sound {lo size : Nat} {w x : Bool} (h : pageCheck lo size w x = true)
    {v : VA} (l : lo ≤ v.toNat) (u : v.toNat < lo + size) :
    pageClass (page v) = some (w,x) := by
  have hk := List.all_eq_true.mp h (v.toNat / 4096 - lo / 4096) (List.mem_range.mpr (by omega))
  rw [show lo / 4096 + (v.toNat / 4096 - lo / 4096) = v.toNat / 4096 by omega] at hk
  exact eq_of_beq hk

theorem roCheck : pageCheck (bias + Facts.load0Vaddr) Facts.load0Memsz false false = true := by
  decide +kernel

theorem textCheck : pageCheck (bias + Facts.load1Vaddr) Facts.load1Memsz false true = true := by
  decide +kernel

theorem relroCheck : pageCheck (bias + Facts.load2Vaddr) Facts.load2Memsz false false = true := by
  decide +kernel

theorem slotCheck : pageCheck (bias + Facts.dataSlot) 8 true false = true := by decide +kernel

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
