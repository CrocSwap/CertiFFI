/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryWitness
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedRow
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.KernelGeneratorRows

/-! The selection loop skips the identity at index zero. Check rows 1 through 15. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open EC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness

def firstPoint := witnessLayout.rodataBase + BitVec.ofNat 64 (witnessLayout.gTableOff + 72)

theorem deployedRow (k : Nat) (hk : k < 15) :
    rowAt virtualByte (firstPoint + BitVec.ofNat 64 (72 * k)) (ctGTableGeVal (k + 1)) := by
  match k with
  | 0 =>
    exact selectedRow virtual_gPoint1 virtual_gFlag1
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 1 =>
    exact selectedRow virtual_gPoint2 virtual_gFlag2
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 2 =>
    exact selectedRow virtual_gPoint3 virtual_gFlag3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 3 =>
    exact selectedRow virtual_gPoint4 virtual_gFlag4
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 4 =>
    exact selectedRow virtual_gPoint5 virtual_gFlag5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 5 =>
    exact selectedRow virtual_gPoint6 virtual_gFlag6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 6 =>
    exact selectedRow virtual_gPoint7 virtual_gFlag7
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 7 =>
    exact selectedRow virtual_gPoint8 virtual_gFlag8
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 8 =>
    exact selectedRow virtual_gPoint9 virtual_gFlag9
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 9 =>
    exact selectedRow virtual_gPoint10 virtual_gFlag10
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 10 =>
    exact selectedRow virtual_gPoint11 virtual_gFlag11
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 11 =>
    exact selectedRow virtual_gPoint12 virtual_gFlag12
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 12 =>
    exact selectedRow virtual_gPoint13 virtual_gFlag13
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 13 =>
    exact selectedRow virtual_gPoint14 virtual_gFlag14
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 14 =>
    exact selectedRow virtual_gPoint15 virtual_gFlag15
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | _ + 15 => omega

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
