/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.CardFrame
public import CertiFFI.Card.Bridge.Base.Interface.TwoRun
public import OSWitness.Standard.V1CallLinuxA

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model OSWitness.Machine OSWitness.Contract OSWitness.Standard CertiFFI.Card
open OSWitness.Linux (linuxOS)
set_option autoImplicit false

/-- The frame invariant the join carries (relative to the entry `s0`, `kE`): `PreservedV1`, the
CONTENT of every low-half byte of `F`, and the chip's DIT/SSBS at EL0 states. -/
def FrameInv (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (F : VA → Prop) (s0 : State) (kE k : OSWitness.Linux.LinuxK) (s : State) : Prop :=
  PreservedV1 (userSide s0) (userSide s) ∧
    (∀ va, F va → va.getLsbD 55 = false →
      (linuxOS vvar vdso fa).space.content k (userSide s) va =
        (linuxOS vvar vdso fa).space.content kE (userSide s0) va) ∧
    (s.regs.PSTATE.EL = 0#2 →
      featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
