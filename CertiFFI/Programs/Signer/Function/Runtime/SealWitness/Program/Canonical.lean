/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Setup

/-! The synthetic machine has three user entries sharing the same page tables,
system registers, and image memory (`virtualByte`):
- `seal`: the post-seal root (`Facts.postSealRootOff`);
- `comparator`: `Words.lessThanBit` (`Facts.lessThanBitOff`) with two 40-byte
  `Words` objects in mapped RW memory (`comparatorArg0`, `comparatorArg1`);
- `ctKernel`: `ct_ecdsa_sign_envelope` (`Facts.ct.envelope`). -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Machine
set_option autoImplicit false

inductive Boot where
  | seal
  | comparator
  | ctKernel
  deriving DecidableEq

/-- Two disjoint 40-byte `Words` objects on mapped RW page `0x20010000` (zero limbs in `virtualByte`). -/
def comparatorArg0 : VA := 0x20010100
def comparatorArg1 : VA := 0x20010200

def dataOf : Boot → VA → BitVec 8
  | .seal => virtualByte
  | .comparator => virtualByte
  | .ctKernel => virtualByte

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
