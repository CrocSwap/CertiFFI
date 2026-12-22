/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectRoute
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PlanPrefix

/-! The first fourteen scans take the back edge, the last falls through.
A scan charges 11 caller cycles and 75 child cycles. All positions below
are elapsed user cycles relative to entry, independent of the requested digit. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
open CertiFFI.Card.Walk.Listing CT0Route CT0Plan CT0LabelPlan CT0Timed
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtTableSelect CtTableSelectRoute
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000

/-- The child starts one cycle after BL, and returns to word 22. -/
def start (i : Nat) := 15 + i*86
def resume (i : Nat) := start i + 82

inductive Position : Nat → Nat → Nat → Nat → Prop
  | init (j : Nat) (hj : j < 15) : Position j j (j+1) 0
  | setup (i j : Nat) (hi : i < 15) (hj : j < 6) :
      Position (start i + j) (15+j) (15+j+1) 0
  | invoke (i : Nat) (hi : i < 15) : Position (start i + 6) 21 22 75
  | update (i j : Nat) (hi : i < 15) (hj : j < 3) :
      Position (resume i + j) (22+j) (22+j+1) 0
  | branch (i : Nat) (hi : i < 15) :
      Position (resume i + 3) 25 (if i+1 < 15 then 15 else 26) 0
  | finish (j : Nat) (hj : j < 15) : Position (1305+j) (26+j) (26+j+1) 0

private theorem headCost : ∀ j : Fin 15,
    elapsed (charge listing cost) 0 j.val = j.val ∧ charge listing cost j.val = 0 := by
  decide +kernel

private theorem scanCost : ∀ j : Fin 26,
    elapsed (charge listing cost) 15 j.val = j.val + (if 6 < j.val then 75 else 0) ∧
    charge listing cost (15+j.val) = (if j.val = 6 then 75 else 0) := by
  decide +kernel

private theorem move {a k y n a' k' y' n' : Nat} (h : Position a k y n)
    (ha : a = a') (hk : k = k') (hy : y = y') (hn : n = n') : Position a' k' y' n' := by
  rwa [← ha,← hk,← hy,← hn]

private theorem scan (i j : Nat) (hi : i < 15) (hj : j < 26)
    (more : i < 14 → j < 11) :
    Position (15 + (i*86 + elapsed (charge listing cost) 15 j)) (15+j)
      (if i < 14 then index 15 25 15 (j+1) else index 15 40 41 (j+1))
      (charge listing cost (15+j)) := by
  have h := scanCost ⟨j,hj⟩
  dsimp only at h
  rw [h.1,h.2]
  unfold index
  by_cases a : j < 6
  · apply move (Position.setup i j hi a) <;> (try simp only [start]) <;> (repeat' split) <;> omega
  by_cases b : j = 6
  · apply move (Position.invoke i hi) <;> (try simp only [start]) <;> (repeat' split) <;> omega
  by_cases d : j < 10
  · apply move (Position.update i (j-7) hi (by omega)) <;>
      (try simp only [resume,start]) <;> (repeat' split) <;> omega
  by_cases e : j = 10
  · apply move (Position.branch i hi) <;> (try simp only [resume,start]) <;> (repeat' split) <;> omega
  apply move (Position.finish (j-11) (by omega)) <;> (repeat' split) <;> omega

theorem position {c : Context} {a k y n : Nat} (h : (path c).visit a k y n) :
    Position a k y n := by
  rcases h with ⟨j,hj,rfl,rfl,rfl,rfl⟩ |
    ⟨d,(⟨i,b,hi,⟨j,hj,rfl,rfl,rfl,rfl⟩,rfl⟩ | ⟨e,⟨j,hj,rfl,rfl,rfl,rfl⟩,rfl⟩),rfl⟩
  · have eq := headCost ⟨j,by omega⟩
    dsimp only at eq
    simp only [Nat.zero_add,eq.1,eq.2,index]
    apply move (Position.init j (by omega)) <;> (repeat' split) <;> omega
  · have eq := scan i j (by omega) (by omega) (fun _ => by omega)
    rw [ite_eq_left hi] at eq
    exact eq
  · have eq := scan 14 j (by decide) (by omega) (fun h => by omega)
    rw [ite_eq_right (by decide : ¬ (14 < 14))] at eq
    exact eq

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
end
