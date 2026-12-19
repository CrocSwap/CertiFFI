/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Controls
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerV2FilterProofs
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.FilterFacts

public section
namespace CertiFFI.Programs.Signer.Runtime.SignerProcessFrame
open CertiFFI.Deploy SignerV1Filter
set_option autoImplicit false

/-- Filter side of the process frame. The OS discharges completed rows for
these numbers and accounts for dispatch, strict mode and empty filters. -/
theorem policy (n : Nat) (bound : n < 2^32) (args : Fin 6 → BitVec 64)
    (live : Seccomp.seccompFa [SealFacts.filterWords] n args ≠ .killProcess) :
    n ∈ ([94, 64, 98, 22] : List Nat) := by
  rw [T3.Control.pins.2.1, seccompFa_v2] at live
  have hn := FilterFacts.filterAllow_sound n args live
  rw [Nat.mod_eq_of_lt bound] at hn
  exact hn

/-- Both creation numbers die for every argument tuple. -/
theorem denied (args : Fin 6 → BitVec 64) :
    Seccomp.seccompFa [SealFacts.filterWords] 220 args = .killProcess ∧
    Seccomp.seccompFa [SealFacts.filterWords] 435 args = .killProcess := by
  simp only [T3.Control.pins.2.1, seccompFa_v2]
  exact ⟨rfl, rfl⟩

/-- A write with an admitted argument tuple for the OS dispatch control. -/
theorem write :
    Seccomp.seccompFa [SealFacts.filterWords] 64 (fun i => BitVec.ofNat 64
      ([1, 0, 1, 0, 0, 0].getD i.val 0)) = .allow := by
  rw [T3.Control.pins.2.1, seccompFa_v2]
  exact FilterFacts.filterAllow_allows_64

end CertiFFI.Programs.Signer.Runtime.SignerProcessFrame
