/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.Statements

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness
open OSWitness.Machine
set_option autoImplicit false

/-- The witness footprint, with iscFv's three components (reviewer-3 C2): low-half, and the code
bytes `[0x48, 0x12c)`, the argument object `[0, 0x48)`, or the stack term `[sp0, 0x10)`
(`sp0 = 0`). -/
def FW (va : VA) : Prop :=
  va.getLsbD 55 = false ∧
    ((∃ j, j < 228 ∧ va = 0x48#64 + BitVec.ofNat 64 j) ∨ (∃ j, j < 72 ∧ va = BitVec.ofNat 64 j) ∨
      va.toNat < 0x10)

/-- The witness rseq area: VA `0x140`, 32 bytes, past the code; its bytes are `0`. -/
def rseqW : VA := 0x140#64

/-- The rseq kernel fields of `kW`'s area, `[0x140, 0x15c)`: the bytes the kernel writes. -/
def KWw (va : VA) : Prop := ∃ j, j < 0x1c ∧ va = rseqW + BitVec.ofNat 64 j

end CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness
