/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.Statements
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVFootprint

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine
set_option autoImplicit false

/-- The witness footprint: the card's own bytes. -/
def FW : OSWitness.Machine.VA → Prop := InFc 0x80#64 0#64 0#64

/-- The witness rseq area (burn-3 cond 3): VA `0x140`, 32 bytes, inside the witness page, past
the code; its bytes are `0`, so `rseq_cs = 0` (no critical section), and it is outside `Fc`. -/
def rseqW : OSWitness.Machine.VA := 0x140#64

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
