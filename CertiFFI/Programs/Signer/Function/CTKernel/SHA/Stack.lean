/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.RevWord
public import CertiFFI.Card.Walk.WordPrefix
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Compress

/-! The SHA schedule in the walker's byte view. The first loop reverses
each input word on load. The second reads three initialized words and
the carry, and writes exactly one additional schedule word. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
set_option autoImplicit false

def scheduleView (b : Bytes 64) : View := fun i =>
  if hi : i < 64 then ((Sha.schedule b 48)[i]'hi).toBitVec else 0

theorem prefix_schedule (b : Bytes 64) (n : Nat) : Prefix b n (scheduleView b) := by
  intro i _ hi
  exact dite_eq_left hi

def Stack (v : Walk.Bytes) (sp : BitVec 64) (b : Bytes 64) (n : Nat) : Prop :=
  Walk.WordPrefix v sp n (scheduleView b)

def store (v : Walk.Bytes) (sp : BitVec 64) (n : Nat) (d : Word) : Walk.Bytes :=
  Walk.patch v (sp + BitVec.ofNat 64 (4 * n)) 4 (fun j => d.extractLsb' (8 * j) 8)

def inputLE (b : Bytes 64) (i : Fin 16) : Word :=
  let j := 4 * i.val
  have _h := b.property
  BitVec.append (BitVec.append (BitVec.append (b.val[j+3]'(by omega)).toBitVec
    (b.val[j+2]'(by omega)).toBitVec) (b.val[j+1]'(by omega)).toBitVec)
    (b.val[j]'(by omega)).toBitVec

variable {v : Walk.Bytes} {sp : BitVec 64} {b : Bytes 64} {n : Nat}

theorem inputLE_read {addr : BitVec 64}
    (src : ∀ k, ∀ hk : k < 64, v (addr + BitVec.ofNat 64 k) =
      some (b.val[k]'(by rw [b.property]; exact hk)).toBitVec)
    (i : Fin 16) (j : Nat) (hj : j < 4) :
    v (addr + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) =
      some ((inputLE b i).extractLsb' (8 * j) 8) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, src _ (by omega)]
  unfold inputLE
  dsimp only
  rw [Walk.word_byte _ _ _ _ _ hj]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> rfl

theorem Stack.empty (v : Walk.Bytes) (sp : BitVec 64) (b : Bytes 64) : Stack v sp b 0 :=
  Walk.WordPrefix.empty _ _ _

theorem Stack.snoc (h : Stack v sp b n) (hn : n < 64) {d : Word}
    (data : d = scheduleView b n) : Stack (store v sp n d) sp b (n+1) := by
  subst d
  exact Walk.WordPrefix.snoc h (by omega) (fun _ _ => rfl)

theorem Stack.load (i : Fin 16) (h : Stack v sp b i.val) :
    Stack (store v sp i.val (Walk.revWord (inputLE b i))) sp b (i.val+1) := by
  apply h.snoc (by omega)
  unfold inputLE
  dsimp only
  rw [Walk.rev32_bytes, prefix_schedule b 64 i.val (by omega) (by omega)]
  change inputWord b i = _
  unfold inputWord
  dsimp only
  rw [← Sha.fromBE_append]
  exact Sha.readBE_bits b i

theorem Stack.expand (hn : n < 48) (h : Stack v sp b (n+16)) :
    let w := scheduleView b
    Stack (store v sp (n+16) (Sha.expandWord (w n) (w (n+1)) (w (n+9)) (w (n+14))))
      sp b (n+17) := by
  dsimp only
  apply h.snoc (by omega)
  simp only [scheduleView, dite_eq_left (show n < 64 by omega),
    dite_eq_left (show n+1 < 64 by omega), dite_eq_left (show n+9 < 64 by omega),
    dite_eq_left (show n+14 < 64 by omega), dite_eq_left (show n+16 < 64 by omega)]
  exact Sha.expand_schedule b n hn

theorem Stack.read (h : Stack v sp b n) (i : Nat) (hi : i < n) :
    ∀ j, j < 4 → v (sp + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      some ((scheduleView b i).extractLsb' (8 * j) 8) := h i hi

end CertiFFI.Programs.Signer.Function.CTKernel.SHA
end
