/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
/-! Trials for `Header.Small`: how many things that move with the load address the example may have beside how many that stay. Counted are PAIRS, at most 1,139; the sizes have a limit of their own.
`header m n` has one function and `m` tables, so `m + 1` things move; the stack, `n` empty arrays and the return address stay, so `n + 2`. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint.PairLimit
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

def table : Constant := ⟨0x1000, [0#8]⟩
def row : ArrayArg := ⟨1, .reg 0, .fixed 0, .read⟩
variable (text : BitVec 64 → Listing.Text)
def header (m n : Nat) : Header := { code := fun base => ⟨base, { text base with count := 1 }, fun _ => 0⟩, data := List.replicate m table, arrays := List.replicate n row, kept := 18, answer := .void }
def empty : (n : Nat) → Rows (List.replicate n row) | 0 => () | n + 1 => ([], empty n)
def held (m n : Nat) : (header text m n).Held := ⟨(), empty n, (), (), (), (), ()⟩

theorem sizes (s : State) : (n : Nat) → (arrayAreas s (List.replicate n row) (empty n)).map (·.size) = List.replicate n 0
  | 0 => rfl
  | n + 1 => congrArg (0 :: ·) (sizes s n)
theorem moves (m n : Nat) (base : BitVec 64) : (header text m n).moving base = 4 :: List.replicate m 1 := by
  simp [Header.moving, Header.tables, header, table]
theorem stays (m n k : Nat) (s : State) : (header text m n).staying s k (held text m n) = k :: (List.replicate n 0 ++ [4]) := by
  have rows : ((header text m n).argumentAreas s (held text m n)).map (·.size) = List.replicate n 0 := by
    show (([] : List Area) ++ arrayAreas s (List.replicate n row) (empty n) ++ []).map (fun a : Area => a.size) = _
    rw [List.nil_append, List.append_nil, sizes]
  show k :: ((header text m n).argumentAreas s (held text m n) ++ ([] : List Area) ++ []).map (fun a : Area => a.size) ++ [4] ++ [] ++ [] ++ [] ++ [] = _
  simp only [List.append_nil]; rw [rows]; simp
/-- What the limit says of this family, for every load address and every state. -/
theorem small_iff (m n k : Nat) (base : BitVec 64) (s : State) :
    (header text m n).Small base s k (held text m n) ↔ (m + 1) * (n + 2) ≤ 1139 ∧ (m + 1) * (k + 4) + (n + 2) * (4 + m) ≤ most := by
  unfold Header.Small
  rw [moves, stays]
  simp

variable (base : BitVec 64) (s : State)
/-! ## Accepted: exactly 1,139 pairs -/
theorem as_before : (header text 16 65).Small base s 16 (held text 16 65) := (small_iff ..).mpr (by decide)
/-- 67 things move. The old rule, at most 17, refused this. -/
theorem many_move : (header text 66 15).Small base s 16 (held text 66 15) := (small_iff ..).mpr (by decide)
/-! ## Refused -/
/-- 60 times 19 is 1,140. -/
theorem one_more : ¬ (header text 59 17).Small base s 16 (held text 59 17) := fun h => absurd ((small_iff ..).mp h) (by decide)
/-- One thing moves, and 1,140 stay. The old rule had no limit for this. -/
theorem many_stay : ¬ (header text 0 1138).Small base s 16 (held text 0 1138) := fun h => absurd ((small_iff ..).mp h) (by decide)
/-- The limit for the sizes is as before: few pairs, and a stack of 8 MiB. -/
theorem too_large : ¬ (header text 0 0).Small base s (2^23) (held text 0 0) := fun h => absurd ((small_iff ..).mp h) (by decide)

/-- What the old rule accepted is accepted, if at most 67 things stay. -/
theorem of_old {H : Header} {base : BitVec 64} {s : State} {n : Nat} {m : H.Held} (old : (H.moving base).length ≤ 17) (few : (H.staying s n m).length ≤ 67)
    (size : (H.moving base).length * (H.staying s n m).sum + (H.staying s n m).length * (H.moving base).sum ≤ most) : H.Small base s n m := ⟨Nat.mul_le_mul old few, size⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint.PairLimit
