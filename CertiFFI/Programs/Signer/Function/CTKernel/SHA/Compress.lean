/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.RoundWords

/-! SHA compression loop invariants for the integer kernel. A word view
can be instantiated with reads from a stack or table. Only the initialized
prefix is constrained. The expansion carries its oldest input across
iterations and the round loop uses a separate copy of the initial state. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
set_option autoImplicit false

abbrev Word := BitVec 32
abbrev View := Nat → Word

def Prefix (b : Bytes 64) (n : Nat) (w : View) : Prop :=
  ∀ i, i < n → ∀ hi : i < 64, w i = ((Sha.schedule b 48)[i]'hi).toBitVec

def Appends (w w' : View) (n : Nat) (v : Word) : Prop :=
  (∀ i, i < n → w' i = w i) ∧ w' n = v

theorem empty (b : Bytes 64) (w : View) : Prefix b 0 w := by
  intro i h
  omega

theorem push {b : Bytes 64} {n : Nat} {w w' : View} {v : Word}
    (h : Prefix b n w) (write : Appends w w' n v)
    (hn : n < 64) (hv : v = ((Sha.schedule b 48)[n]'hn).toBitVec) :
    Prefix b (n+1) w' := by
  intro i hi bound
  by_cases he : i = n
  · subst i
    exact write.2.trans hv
  · have lt : i < n := by omega
    exact (write.1 i lt).trans (h i lt bound)

def inputWord (b : Bytes 64) (i : Fin 16) : Word :=
  let j := 4 * i.val
  have _h := b.property
  ((b.val[j]'(by omega)).toBitVec ++ (b.val[j+1]'(by omega)).toBitVec ++
    (b.val[j+2]'(by omega)).toBitVec) ++ (b.val[j+3]'(by omega)).toBitVec

theorem load_step {b : Bytes 64} {w w' : View} (i : Fin 16)
    (h : Prefix b i.val w) (write : Appends w w' i.val (inputWord b i)) :
    Prefix b (i.val+1) w' := by
  apply push h write (by omega)
  unfold inputWord
  dsimp only
  rw [← Sha.fromBE_append]
  exact Sha.readBE_bits b i

def Expanding (b : Bytes 64) (n : Nat) (w : View) (carry : Word) : Prop :=
  Prefix b (n+16) w ∧ carry = w n

theorem start_expand {b : Bytes 64} {w : View} (h : Prefix b 16 w) :
    Expanding b 0 w (w 0) := ⟨h, rfl⟩

theorem expand_step {b : Bytes 64} {w w' : View} {carry : Word} {n : Nat} (hn : n < 48)
    (h : Expanding b n w carry)
    (write : Appends w w' (n+16) (Sha.expandWord carry (w (n+1)) (w (n+9)) (w (n+14)))) :
    Expanding b (n+1) w' (w (n+1)) := by
  refine ⟨push h.1 write (by omega) ?_, (write.1 (n+1) (by omega)).symm⟩
  rw [h.2, h.1 n (by omega) (by omega), h.1 (n+1) (by omega) (by omega),
    h.1 (n+9) (by omega) (by omega), h.1 (n+14) (by omega) (by omega)]
  exact Sha.expand_schedule b n hn

structure Lanes where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  f : Word
  g : Word
  h : Word

def lanes (s : Sha256State) : Lanes :=
  ⟨s.h0.toBitVec, s.h1.toBitVec, s.h2.toBitVec, s.h3.toBitVec,
    s.h4.toBitVec, s.h5.toBitVec, s.h6.toBitVec, s.h7.toBitVec⟩

def update (x : Lanes) (k w : Word) : Lanes :=
  let t := Sha.mix1 x.e x.f x.g x.h k w
  ⟨Sha.mix2 x.a x.b x.c + t, x.a, x.b, x.c, t + x.d, x.e, x.f, x.g⟩

theorem update_eq (s : Sha256State) (k w : UInt32) :
    update (lanes s) k.toBitVec w.toBitVec = lanes (Sha.round s k w) := by
  have h := Sha.round_bits s k w
  dsimp only [update, lanes]
  rw [h.1, h.2]
  rfl

def Table (k : View) : Prop :=
  ∀ i, ∀ hi : i < 64, k i = (Sha.constants[i]'(by rw [Sha.constants_size]; exact hi)).toBitVec

def Working (s : Sha256State) (b : Bytes 64) (n : Nat) (x : Lanes) : Prop :=
  ∃ hn : n ≤ 64, x = lanes (Sha.rounds s (Sha.schedule b 48) n hn)

theorem start_rounds (s : Sha256State) (b : Bytes 64) :
    Working s b 0 (lanes s) := ⟨by decide, rfl⟩

theorem round_step {s : Sha256State} {b : Bytes 64} {x : Lanes} {k w : View} {n : Nat}
    (hn : n < 64) (h : Working s b n x) (hk : Table k) (hw : Prefix b 64 w) :
    Working s b (n+1) (update x (k n) (w n)) := by
  obtain ⟨bound, rfl⟩ := h
  refine ⟨hn, ?_⟩
  rw [hk n hn, hw n hn hn, update_eq]
  rfl

def addInitial (x y : Lanes) : Lanes :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d,
    x.e + y.e, x.f + y.f, x.g + y.g, x.h + y.h⟩

theorem add_eq (s t : Sha256State) :
    addInitial (lanes t) (lanes s) = lanes (Sha.feed s t) := by
  simp only [lanes, addInitial, Sha.feed, UInt32.toBitVec_add]
  congr 1 <;> exact BitVec.add_comm _ _

theorem finish {s : Sha256State} {b : Bytes 64} {x : Lanes} (h : Working s b 64 x) :
    addInitial x (lanes s) = lanes (Sha.compress s b) := by
  obtain ⟨bound, rfl⟩ := h
  exact add_eq s (Sha.rounds s (Sha.schedule b 48) 64 bound)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA
end
