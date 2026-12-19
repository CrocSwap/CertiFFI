/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta.AllocMeta
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

variable {v w : View} {lo m t : VA} {n : Nat} {P : List PageS} {live : List (VA × Nat)}

private theorem half_bound {a : VA} {u : Nat} (h : readLE v a 2 = some u) : u < 2^16 := by
  cases h0 : v.mem a with
  | none => simp [readLE, h0] at h
  | some b =>
    cases h1 : v.mem (addr a 1) with
    | none => simp [readLE, h0, h1] at h
    | some c =>
      simp [readLE, h0, h1] at h
      have := b.isLt
      have := c.isLt
      omega

/-- The two-byte capacity bounds the 32-bit used count, including after a pop. -/
theorem PageMeta.used_bound {q : PageS} (h : PageMeta v q.g q.free q.loc q.alloc) :
    q.alloc.length < 2^16 := by
  obtain ⟨⟨_, _, _, cap⟩, _, _, _, _, _, _, perm, _⟩ := h
  have bound := half_bound cap
  have len := perm.length_eq
  simp only [List.length_append, PageG.blocks, List.length_map, List.length_range] at len
  omega

/-- Nonzero machine head and the page representation determine the active head, which
starts after the descriptor even for external page descriptors. -/
theorem PageMeta.active_head {q : PageS} {a : VA}
    (h : PageMeta v q.g q.free q.loc q.alloc) (nz : a ≠ 0#64)
    (read : rd64 v (addr q.g.base 8) = some a) :
    (∃ tail, q.free = a :: tail) ∧ q.g.base.toNat + 64 ≤ a.toNat := by
  obtain ⟨_, _, _, start, last, ⟨b, hb, chain⟩, _, perm, _⟩ := h
  cases Option.some.inj (read.symm.trans hb)
  have active : ∃ tail, q.free = a :: tail := by
    cases e : q.free with
    | nil =>
      rw [e, Chain] at chain
      exact (nz chain).elim
    | cons c cs =>
      rw [e, Chain] at chain
      exact ⟨cs, by rw [chain.1]⟩
  refine ⟨active, ?_⟩
  obtain ⟨tail, ht⟩ := active
  have ha : a ∈ q.g.blocks := perm.mem_iff.mp (by simp [ht])
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have := Nat.mul_le_mul_right q.g.bsize (Nat.le_of_lt (List.mem_range.mp hi))
  rw [PageG.block, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
end
