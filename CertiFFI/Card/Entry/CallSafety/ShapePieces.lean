/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksLists

/-! PIECES: whoever has a list of pieces of memory with no byte in common finds ONE memory in which all of them stand, and which is as before everywhere else.
Each shape that is made of fields, links and records is such a list; what is left for it is arithmetic on offsets. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk (Bytes)
set_option autoImplicit false

/-- `size` bytes from `at_` on, with their contents. -/
structure Piece where (at_ : BitVec 64) (size : Nat) (bytes : Nat → BitVec 8)

def Piece.Covers (p : Piece) (q : BitVec 64) : Prop := (q - p.at_).toNat < p.size
instance (p : Piece) (q : BitVec 64) : Decidable (p.Covers q) := inferInstanceAs (Decidable (_ < _))

/-- The first piece that covers an address gives its byte. -/
def written (V : Bytes) (ps : List Piece) : Bytes := fun q =>
  match ps with
  | [] => V q
  | p :: ps => if p.Covers q then some (p.bytes (q - p.at_).toNat) else written V ps q

/-- No address lies in two pieces. -/
def Disjoint (ps : List Piece) : Prop := ps.Pairwise fun a b => ∀ q, a.Covers q → ¬ b.Covers q

theorem written_outside (V : Bytes) : (ps : List Piece) → (q : BitVec 64) → (∀ p ∈ ps, ¬ p.Covers q) → written V ps q = V q
  | [], _, _ => rfl
  | p :: ps, q, h => by
    rw [written, if_neg (h p List.mem_cons_self)]
    exact written_outside V ps q fun a m => h a (List.mem_cons_of_mem _ m)

theorem Piece.covers_at (p : Piece) {i : Nat} (hi : i < p.size) (small : p.size ≤ 2^64) :
    (p.at_ + BitVec.ofNat 64 i - p.at_).toNat = i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- THE POINT: every piece stands there. -/
theorem written_holds (V : Bytes) : (ps : List Piece) → Disjoint ps → (∀ p ∈ ps, p.size ≤ 2^64) →
    ∀ p ∈ ps, Versions.View (written V ps) p.at_ p.size p.bytes
  | [], _, _, _, m => absurd m List.not_mem_nil
  | a :: ps, d, small, p, m => by
    intro i hi
    have here := p.covers_at hi (small p m)
    have mine : p.Covers (p.at_ + BitVec.ofNat 64 i) := by unfold Piece.Covers; rw [here]; exact hi
    rcases List.mem_cons.1 m with rfl | m
    · rw [written, if_pos mine, here]
    · have no : ¬ a.Covers (p.at_ + BitVec.ofNat 64 i) := fun h => (List.pairwise_cons.1 d).1 p m _ h mine
      rw [written, if_neg no]
      exact written_holds V ps (List.pairwise_cons.1 d).2 (fun b n => small b (List.mem_cons_of_mem _ n)) p m i hi

/-- Two pieces below 2^55 that lie one behind the other have no byte in common. -/
theorem Piece.apart {a b : Piece} (ha : a.at_.toNat + a.size ≤ 2^55) (hb : b.at_.toNat + b.size ≤ 2^55)
    (sep : a.at_.toNat + a.size ≤ b.at_.toNat ∨ b.at_.toNat + b.size ≤ a.at_.toNat) (q : BitVec 64) : a.Covers q → ¬ b.Covers q := by
  unfold Piece.Covers
  intro x y
  rw [BitVec.toNat_sub] at x y
  have := q.isLt
  omega
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
