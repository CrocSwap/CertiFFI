/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Setup
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SealFacts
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
    AllBlockableBlocked k (r.tidOf r.main) ∧ k.seccompFilters = [SealFacts.filterWords]

/-- Scan every bin of the main process heap, including the last one. -/
def layout (r : LaunchRecord) (bits : Nat) : AllocLayout where
  pageMap := r.base + BitVec.ofNat 64 Facts.miPageMapOff
  l1Len := 2 ^ (bits - SealFacts.l1Shift)
  l2Len := 2 ^ SealFacts.l2Bits
  abandoned := (List.range (SealFacts.lastBin + 1)).map fun i =>
    r.base + BitVec.ofNat 64 (Facts.mi.processHeapMain + SealFacts.counterOff +
      SealFacts.stride * i)

/-- The ELF gives bounds, not a runtime choice. Read the actual maximum at
the same junction where SealAlloc scans the map. -/
def dimensions (r : LaunchRecord) (bits : Nat) (s : State) : Prop :=
  SealFacts.minBits ≤ bits ∧ bits ≤ SealFacts.maxBits ∧
    read64 (CertiFFI.Card.OS.Standard.abiView (userSide s)) (r.base + BitVec.ofNat 64 SealFacts.maxAddressOff) =
      some (BitVec.ofNat 64 (2 ^ bits))

end CertiFFI.Programs.Signer.Runtime.T3
