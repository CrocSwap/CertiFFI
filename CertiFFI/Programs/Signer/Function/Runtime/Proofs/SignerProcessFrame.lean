/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Controls
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerV2FilterProofs
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.FilterFacts

public section
namespace CertiFFI.Programs.Signer.Runtime.SignerProcessFrame
open SignerV1Filter
set_option autoImplicit false

/-- Filter side of the process frame. The OS discharges completed rows for
these numbers and accounts for dispatch, strict mode and empty filters. -/
theorem policy (n : Nat) (bound : n < 2^32) (args : Fin 6 → BitVec 64)
    (live : OSWitness.Linux.Seccomp.seccompFa [SignerV1Filter.v2Prog] n args ≠ .killProcess) :
    n ∈ ([94, 64, 98, 22] : List Nat) := by
  rw [seccompFa_v2] at live
  have hn := FilterFacts.filterAllow_sound n args live
  rw [Nat.mod_eq_of_lt bound] at hn
  exact hn

/-- Both creation numbers die for every argument tuple. -/
theorem denied (args : Fin 6 → BitVec 64) :
    OSWitness.Linux.Seccomp.seccompFa [SignerV1Filter.v2Prog] 220 args = .killProcess ∧
    OSWitness.Linux.Seccomp.seccompFa [SignerV1Filter.v2Prog] 435 args = .killProcess := by
  simp only [seccompFa_v2]
  exact ⟨rfl, rfl⟩

/-- A write with an admitted argument tuple for the OS dispatch control. -/
theorem write :
    OSWitness.Linux.Seccomp.seccompFa [SignerV1Filter.v2Prog] 64 (fun i => BitVec.ofNat 64
      ([1, 0, 1, 0, 0, 0].getD i.val 0)) = .allow := by
  rw [seccompFa_v2]
  exact FilterFacts.filterAllow_allows_64

end CertiFFI.Programs.Signer.Runtime.SignerProcessFrame
