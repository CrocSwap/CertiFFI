/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.ReadScalar

open IsaWitness.Release.Export.SvebM1b (pair16)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.ByteReads
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open KitMem SvebM1b IsaWitness.Std.Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

/-- Both loads in instruction order, on the live bytes at child entry. -/
structure Reads (s : State) (p : BitVec 64) (bs : Vector (BitVec 8) 32) : Prop where
  pointer : s.regs.gpr[1] = p
  upper : ReadOK s (el0ReadByte? (seeReset s)) (p + 16#64) 16
    (pair16 (scalarWord bs 16 (by decide)) (scalarWord bs 24 (by decide)))
  lower : ReadOK s (el0ReadByte? (seeReset s)) p 16
    (pair16 (scalarWord bs 0 (by decide)) (scalarWord bs 8 (by decide)))

theorem ofBuffer {s : State} {p : BitVec 64} {bs : Vector (BitVec 8) 32}
    (ptr : s.regs.gpr[1] = p) (buf : ScalarBuffer s (el0ReadByte? (seeReset s)) p bs) :
    Reads s p bs := by
  have lower := buf.pair 0 (by decide)
  rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at lower
  exact ⟨ptr, buf.pair 16 (by decide), lower⟩

end CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.ByteReads
end
