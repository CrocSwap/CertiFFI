/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.KernelSeal
public import OSWitness.Linux.Calls.B2Witness

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Linux

/-- A synthetic fprog at 0x100 with its instruction array at 0x200.
This is a satisfiability test, not an execution record. -/
private def byte (a : VA) : Option (BitVec 8) :=
    let n := a.toNat
    let w := if n < 264 then SealFacts.filterWords.length else
      if n < 512 then 512 else SealFacts.filterWords[(n - 512) / 8]?.getD 0
    some (BitVec.ofNat 8 (w / 256 ^ (n % 8)))

private def input (r : UserRegs) (prev : List (List Nat)) : CallInput LinuxK Nat :=
  ⟨fun j => if j = 0 then 1 else if j = 2 then 256 else 0,
   ⟨r, fun _ => none, byte⟩, { v1QuietK 1 0 with seccompFilters := prev }, 1⟩

private theorem words (r : UserRegs) (prev : List (List Nat)) :
    FprogAt (input r prev) SealFacts.filterWords := by
  have hm : space.content (input r prev).k (input r prev).user = byte := by
    funext a
    simp [AddrSpaceSpec.content, input, byte]
  unfold FprogAt
  simp only [hm]
  change readLE byte 256 2 = _ ∧ _
  refine ⟨by decide +kernel, 512, ?_, ?_⟩
  · change readLE byte 264 8 = some 512
    decide +kernel
  have h : ∀ j : Fin SealFacts.filterWords.length,
      readLE byte (512#64 + BitVec.ofNat 64 (8 * j.val)) 8 =
        some SealFacts.filterWords[j.val] := by decide +kernel
  intro j hj
  exact h ⟨j, hj⟩

/-- The very same success path seals for an empty prior list and fails the
exact filter test for every nonempty prior list. -/
theorem seal_install_control (r : UserRegs) (prev : List (List Nat)) :
    ∃ (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u : UserSide),
      i.k.seccompFilters = prev ∧ fdArg (i.args 0) = seccompSetModeFilter ∧
      FprogAt i SealFacts.filterWords ∧ seccompRow i (.done e u) ∧ e.ret = .ok 0 ∧
      (SealedK sealLauncher i.tid e.k' ↔ prev = []) := by
  let i := input r prev
  let u := { i.user with regs := (Ret.ok 0).regs i.user.regs }
  have op : fdArg (i.args 0) = seccompSetModeFilter := rfl
  have row := B2Witness.seccompRow_filter_admits i op SealFacts.filterWords
    (by decide) (by decide) (words r prev) u rfl (fun _ _ => .inl rfl) rfl
  refine ⟨i, _, u, rfl, op, words r prev, row, rfl, ?_⟩
  apply seal_install row op rfl (words r prev) rfl rfl rfl _ rfl
  refine handled_7_11 (k := i.k) (tid := i.tid) (by rfl) ?_
  intro n hd _
  by_cases hn : n = 7 ∨ n = 11
  · exact hn
  · exact (hd (by simp [i, input, v1QuietK, v1Action, hn, sigDfl])).elim

/-- Keeping the image, mask and tid fixed, clearing noNewPrivs evades the older
predicate but is rejected by the deployment seal. -/
theorem noNewPrivs_control (r : LaunchRecord) :
    ∃ k : LinuxK, SealedK sealLauncher (r.tidOf r.main) k ∧
      sealedK r { k with noNewPrivs := false } ∧
      ¬ SealedK sealLauncher (r.tidOf r.main) { k with noNewPrivs := false } := by
  let k := { v1QuietK (r.tidOf r.main) 0 with seccompFilters := sealLauncher.filters }
  refine ⟨k, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => Bool.false_ne_true h.nnp⟩
  refine seal_of_record (r := r) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
  intro n hd _
  by_cases hn : n = 7 ∨ n = 11
  · exact hn
  · exact (hd (by simp [k, v1QuietK, v1Action, hn, sigDfl])).elim

end CertiFFI.Programs.Signer.Runtime.T3
