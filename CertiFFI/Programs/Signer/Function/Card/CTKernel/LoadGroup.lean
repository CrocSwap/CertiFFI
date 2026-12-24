/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.LoadOffset
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.PlacedBL

/-! Call sites of one function that share a destination, at every load address. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Standalone
set_option autoImplicit false

variable [Load]

/-- The check compares distances only. -/
theorem placedGroup (t u : Listing.Text) {E : Env} {words : Nat → BitVec 32} {n : Nat} {sites : List Nat}
    (code : ∀ i < n, E.code (base t + t.entry + BitVec.ofNat 64 (4 * i)) (words i))
    (dst : ∃ w, E.code (base u + u.entry + BitVec.ofNat 64 (4 * 0)) w)
    (ok : (decide (locate u + 4 * 0 < 2^23) && sites.all (fun i =>
      let imm := (words i).extractLsb' 0 26
      decide (i < n) && blCheck (words i) && decide (Branch.BL.encode imm = words i) &&
        decide (Table.destination (BitVec.ofNat 64 (locate t + 4 * i)) imm =
          BitVec.ofNat 64 (locate u + 4 * 0)))) = true) :
    ∀ i ∈ sites, ∃ w imm, BlSite E (base t + t.entry + BitVec.ofNat 64 (4 * i))
      (base u + u.entry + BitVec.ofNat 64 (4 * 0)) w imm := by
  rw [Bool.and_eq_true] at ok
  refine placedBLs (pc := fun i => base t + t.entry + BitVec.ofNat 64 (4 * i)) code dst
    (siteLow u (4 * 0) ok.1) ?_
  rw [List.all_eq_true]
  intro i hi
  have h := List.all_eq_true.mp ok.2 i hi
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, decide_eq_true (branchAt t u (4 * i) (4 * 0) _ h.2)⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
