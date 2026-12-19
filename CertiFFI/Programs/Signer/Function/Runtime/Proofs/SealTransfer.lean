/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealScanProof

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3.Scan
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std.UserView.Abi
open OSWitness.Contract (UserSide userSide)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std (State)

/-- A partial byte dump need not contain unrelated code or heap bytes. It
must be accurate for every byte it supplies at this specific cut. -/
theorem read_of_dump {v t : View}
    (exactByte : ∀ p b, v.mem p = some b → t.mem p = some b)
    {p : VA} {n w : Nat} (h : readLE v p n = some w) : readLE t p n = some w := by
  induction n generalizing p w with
  | zero => exact h
  | succ n ih =>
    cases hm : v.mem p with
    | none => simp [readLE, hm] at h
    | some b =>
      cases hr : readLE v (addr p 1) n with
      | none => simp [readLE, hm, hr] at h
      | some rest =>
        simp only [readLE, hm, hr] at h
        simp only [readLE, exactByte p b hm, ih hr]
        exact h

theorem word_of_dump {v t : View}
    (exactByte : ∀ p b, v.mem p = some b → t.mem p = some b)
    {p w : VA} (h : read64 v p = some w) : read64 t p = some w := by
  unfold read64 at *
  cases hr : readLE v p 8 with
  | none => simp [hr] at h
  | some x => rw [read_of_dump exactByte hr]; rwa [hr] at h

theorem table_of_dump {v t : View} {p : VA} {n : Nat} {f g : VA → Bool}
    (exactByte : ∀ a b, v.mem a = some b → t.mem a = some b)
    (step : ∀ w, f w = true → g w = true)
    (h : table v p n f = true) : table t p n g = true := by
  apply table_iff.mpr
  intro i hi
  obtain ⟨w, hw, hn⟩ := table_iff.mp h i hi
  exact ⟨w, word_of_dump exactByte hw, fun nz => step w (hn nz)⟩

/-- B26–30. A successful scan of a byte dump transfers to the actual ABI
view when the bytes and the TLS word are bound to that very state. -/
theorem allocation_of_dump {r : LaunchRecord} {bits : Nat} {s : State} {v : View}
    (exactByte : ∀ a b, v.mem a = some b → (userSide s).mem a = some b)
    (scan : check (layout r bits) v (userSide s).regs.tlsRW = true) :
    SealAlloc (layout r bits) (userSide s) := by
  let t := abiView (userSide s)
  have ht : ∀ a b, v.mem a = some b → t.mem a = some b := exactByte
  apply allocation
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, tables] at scan ⊢
  refine ⟨?_, fun a ha => word_of_dump ht (scan.2 a ha)⟩
  cases hr : read64 v (layout r bits).pageMap with
  | none => simp [hr] at scan
  | some root =>
    rw [word_of_dump ht hr]
    simp only [hr, Option.any_some, Bool.and_eq_true] at scan ⊢
    refine ⟨scan.1.1, table_of_dump ht ?_ scan.1.2⟩
    intro l2 h
    unfold owners at h ⊢
    refine table_of_dump ht ?_ h
    intro page hp
    exact beq_iff_eq.mpr (word_of_dump ht (beq_iff_eq.mp hp))

end CertiFFI.Programs.Signer.Runtime.T3.Scan
