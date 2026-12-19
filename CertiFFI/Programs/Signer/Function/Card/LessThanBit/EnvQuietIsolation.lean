/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Vdso
public import OSWitness.Contract.Effects

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Contract OSWitness.Linux
set_option autoImplicit false

/-- The 8 bytes of `rseq_cs` of `tid`'s registered rseq area (if any) are no top-byte alias of a
vvar byte (a vvar update is seen at every alias under TBI, D2475), no synchronization location and
owned by no other thread. -/
def RseqCsIsolated (tid : Nat) (k : LinuxK) : Prop :=
  ∀ a, k.rseqReg tid = some a → ∀ i < 8,
    (∀ w, VvarByte k w → ¬ TagAlias w (a.1 + 8#64 + BitVec.ofNat 64 i)) ∧
      ¬ k.syncSet (a.1 + 8#64 + BitVec.ofNat 64 i) ∧
      ∀ t', t' ≠ tid → k.owner (a.1 + 8#64 + BitVec.ofNat 64 i) ≠ some t'

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
