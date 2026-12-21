/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Setup
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerV2Filter
public import OSWitness.Linux.V1SignalsDefs

@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

open IsaWitness.Std.UserView.Abi (read64)

/-- The single signer thread after v1_seal. The installed filter is the array
read from the same image as the card. -/
def sealedK (r : LaunchRecord) (k : LinuxK) : Prop :=
  k.threads = [r.tidOf r.main] ∧ k.dumpable = false ∧ k.mlockedAll = true ∧
    AllBlockableBlocked k (r.tidOf r.main) ∧ k.seccompFilters = [SignerV1Filter.v2Prog]

/-- Bump-arena placeholder `AllocLayout` (no mimalloc page-map or abandoned bins). -/
def layout (r : LaunchRecord) (_ : Nat) : AllocLayout where
  pageMap := r.base + BitVec.ofNat 64 Facts.arena.base
  l1Len := 0
  l2Len := 0
  abandoned := []

def dimensions (_ : LaunchRecord) (_ : Nat) (_ : State) : Prop := True

end CertiFFI.Programs.Signer.Runtime.T3
