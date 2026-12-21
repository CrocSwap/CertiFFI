/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.PairWords
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Stack
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Layout

/-! The compression state as eight native words. Reading pairs and
storing the accumulated pairs use the same little-endian representation. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
open KernelLayout
set_option autoImplicit false

def Buffer {n : Nat} (v : Walk.Bytes) (addr : BitVec 64) (b : Bytes n) : Prop :=
  ∀ i : Fin n, v (addr + BitVec.ofNat 64 i.val) = some (byte b i).toBitVec

def stateView (s : Sha256State) : View := fun i => (Sha.stateWord s i).toBitVec

theorem native_slice (s : Sha256State) (i j : Nat) (hi : i < 8) (hj : j < 4) :
    (byte (Sha.nativeState s) ⟨4 * i + j, by omega⟩).toBitVec =
      (stateView s i).extractLsb' (8 * j) 8 := by
  rw [Sha.native_byte]
  simp only [show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> rfl

variable {v : Walk.Bytes} {addr : BitVec 64} {s : Sha256State}

theorem native_iff :
    Buffer v addr (Sha.nativeState s) ↔ Walk.WordPrefix v addr 8 (stateView s) := by
  constructor
  · intro h i hi j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← native_slice s i j hi hj]
    exact h ⟨4 * i + j, by omega⟩
  · intro h k
    have eq : k = (⟨4 * (k.val / 4) + k.val % 4, by omega⟩ : Fin 32) := Fin.ext (by simp; omega)
    rw [eq, native_slice _ _ _ (by omega) (by omega)]
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using
      h (k.val / 4) (by omega) (k.val % 4) (by omega)

theorem load_state (h : Buffer v addr (Sha.nativeState s)) (i : Nat) (hi : i+1 < 8)
    (j : Nat) (hj : j < 8) :
    v (addr + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      some ((Walk.WordPrefix.pair (stateView s i) (stateView s (i+1))).extractLsb' (8 * j) 8) :=
  (native_iff.mp h).readPair i hi j hj

def Lanes.view (x : Lanes) : View
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d
  | 4 => x.e
  | 5 => x.f
  | 6 => x.g
  | _ => x.h

theorem lanes_view (s : Sha256State) : (lanes s).view = stateView s := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

theorem store_state {x : Lanes} {b : Bytes 64} (h : Working s b 64 x)
    (writes : Walk.WordPrefix v addr 8 (addInitial x (lanes s)).view) :
    Buffer v addr (Sha.nativeState (Sha.compress s b)) := by
  rw [finish h, lanes_view] at writes
  exact native_iff.mpr writes

end CertiFFI.Programs.Signer.Function.CTKernel.SHA
end
