/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.ContractClaims

/-!
# CertiFFI.Programs.Signer.Function.Runtime.Proofs.WinSpecControls (D2592 G3 / L48, L55, L56)

Structural instantiation and mutation controls for `cardImage` and `cardWin`:
- `cardImage` matches `⟨P.card.entry, P.card.len, P.card.code⟩`, and flipping a single byte in
  `P.card.code` changes `cardImage`.
- `cardWin` fixes `Rw = fun _ => False` and `F` independent of post-step state.
-/

public section
namespace CertiFFI.Programs.Signer.Runtime
open OSWitness.Machine OSWitness.Contract
open CertiFFI.Programs.Signer.Function.Deploy
set_option autoImplicit false

/-- **G3 / L55 (`cardImage`)**: `cardImage P` projects `entry`, `len`, and `code` directly. -/
theorem cardImage_fields (P : CertiFFI.Abi.ProgramFacts) :
    cardImage P = ⟨P.card.entry, P.card.len, P.card.code⟩ := rfl

/-- Negative control (G3 / L55): perturbing a single byte at an in-bounds offset `i` of
`P.card.code` (via `^^^ 1#8`) changes `cardImage`. -/
theorem cardImage_mutated_byte_ne (P P' : CertiFFI.Abi.ProgramFacts) (i : Nat) (b : BitVec 8)
    (h1 : P.card.code[i]? = some b) (h2 : P'.card.code[i]? = some (b ^^^ 1#8)) :
    cardImage P ≠ cardImage P' := by
  intro heq
  unfold cardImage at heq
  injection heq with _ _ hcode
  have hbi : P.card.code[i]? = P'.card.code[i]? := congrArg (fun l => l[i]?) hcode
  rw [h1, h2] at hbi
  have hbv : b = b ^^^ 1#8 := Option.some.inj hbi
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD 0) hbv
  simp only [BitVec.getLsbD_xor] at hbit
  cases b.getLsbD 0 <;> simp at hbit

/-- **G3 / L56 (`cardWin`)**: `cardWin b P F` fixes `Rw = fun _ => False`. -/
theorem cardWin_rw_empty (b : VA) (P : CertiFFI.Abi.ProgramFacts) (F : VA → Prop) (u : UserSide) :
    (cardWin b P F).Rw u = fun _ => False := rfl

/-- **G3 / L56 (`cardWin`)**: `cardWin b P F` fixes `F` independently of `u`. -/
theorem cardWin_F_const (b : VA) (P : CertiFFI.Abi.ProgramFacts) (F : VA → Prop) (u : UserSide) :
    (cardWin b P F).F u = F := rfl

end CertiFFI.Programs.Signer.Runtime
