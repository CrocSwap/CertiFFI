/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Loads

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

/-- The next n bytes of the ELF string agree with a smaller byte reader. -/
def Extract (s : String) (off n : Nat) (read : Nat → BitVec 8) : Prop :=
  ∀ i < n, fileByte s (off + i) = read i

theorem file_left (a b : String) {i : Nat} (h : 2* i + 1 < a.length) :
    fileByte (a ++ b) i = fileByte a i := by
  unfold fileByte hexByteAt
  rw [String.length_append, ite_eq_left (by omega), ite_eq_left h, String.toList_append]
  have ha : 2* i + 1 < a.toList.length := by rwa [String.length_toList]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha,
    List.getElem?_append_left (Nat.lt_trans (Nat.lt_succ_self _) ha)]

theorem file_right {a : String} {n : Nat} (h : a.length = 2* n) (b : String) (i : Nat) :
    fileByte (a ++ b) (n + i) = fileByte b i := by
  unfold fileByte hexByteAt
  rw [String.length_append, String.toList_append]
  have len : a.toList.length = 2* n := by rwa [String.length_toList]
  simp only [show 2*(n+ i)+1 < a.length + b.length ↔ 2* i+1 < b.length by omega]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : a.toList.length ≤ 2*(n+ i)),
    List.getElem?_append_right (by omega : a.toList.length ≤ 2*(n+ i)+1), len,
    show 2*(n+ i) - 2* n = 2* i by omega, show 2*(n+ i)+1-2* n = 2* i+1 by omega]

theorem selectChunk (xs : List String) (s : String) (ys : List String)
    {n k total tail : Nat} (full : (String.join (xs ++ s :: ys)).length = total)
    (rest : (String.join (s :: ys)).length = tail)
    (sumEq : total = 2* n + tail) (w : s.length = 2*k) :
    Extract (String.join (xs ++ s :: ys)) n k (fileByte s) := by
  rw [String.join_append] at full ⊢
  rw [String.length_append] at full
  have width : (String.join xs).length = 2* n := by omega
  intro i hi
  rw [file_right width, String.join_cons, file_left _ _ (by omega)]

def nibble (c : Char) := if c.isDigit then c.toNat - 48 else c.toNat - 87

def charsByte (l : List Char) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (16 * nibble (l.getD (2 * i) '0') + nibble (l.getD (2 * i + 1) '0'))

def Decoded (s : String) (n : Nat) (f : Nat → BitVec 8) : Prop :=
  s.length = 2* n ∧ ∀ i < n, fileByte s i = f i

theorem literalBytes (cs : List Char) (n : Nat) (h : cs.length = 2* n) :
    Decoded (String.ofList cs) n (charsByte cs) := by
  refine ⟨by rwa [String.length_ofList], ?_⟩
  intro i hi
  unfold fileByte hexByteAt
  rw [String.length_ofList, String.toList_ofList, ite_eq_left (by omega)]
  rfl

def combineBytes (n : Nat) (f g : Nat → BitVec 8) (i : Nat) :=
  if i < n then f i else g (i-n)

theorem combine {a b : String} {n m : Nat} {f g : Nat → BitVec 8}
    (l : Decoded a n f) (r : Decoded b m g) :
    Decoded (a ++ b) (n+m) (combineBytes n f g) := by
  refine ⟨by rw [String.length_append, l.1, r.1]; omega, ?_⟩
  intro i hi
  unfold combineBytes
  split
  · rename_i h
    have := l.1
    rw [file_left _ _ (by omega), l.2 i h]
  · rename_i h
    have eq := file_right l.1 b (i-n)
    rw [show n+(i-n) = i by omega] at eq
    exact eq.trans (r.2 _ (by omega))

theorem extracted {s a : String} {off n : Nat} {f : Nat → BitVec 8}
    (e : Extract s off n (fileByte a)) (d : Decoded a n f) : Extract s off n f :=
  fun i hi => (e i hi).trans (d.2 i hi)


def matchesBytes (f : Nat → BitVec 8) (start count : Nat) (g : Nat → BitVec 8) : Bool :=
  (List.range count).all fun i => f (start + i) == g i

theorem subExtract {s : String} {off n : Nat} {f g : Nat → BitVec 8}
    (e : Extract s off n f) (start count : Nat) (h : start + count ≤ n)
    (ok : matchesBytes f start count g = true) : Extract s (off + start) count g := by
  intro i hi
  rw [Nat.add_assoc, e _ (by omega)]
  exact eq_of_beq (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

theorem joinExtract {s : String} {off m n : Nat} {f : Nat → BitVec 8}
    (a : Extract s off m f) (b : Extract s (off + m) n (fun i => f (m + i))) :
    Extract s off (m+n) f := by
  intro i hi
  by_cases h : i < m
  · exact a i h
  · have t := b (i-m) (by omega)
    dsimp only at t
    rw [Nat.add_assoc, Nat.add_sub_cancel' (by omega : m ≤ i)] at t
    exact t


theorem virtualText {off n : Nat} {f : Nat → BitVec 8} (e : Extract SignerImage.seg1 off n f)
    (bound : off + n ≤ Facts.load1Filesz) (i : Nat) (h : i < n) :
    virtualByte (BitVec.ofNat 64 (bias + (Facts.load1Vaddr + off)) + BitVec.ofNat 64 i) = f i := by
  rw [← BitVec.ofNat_add, Nat.add_assoc, Nat.add_assoc, ← e i h]
  exact text_contents _ (by omega)

theorem virtualRO {off n : Nat} {f : Nat → BitVec 8} (e : Extract SignerImage.seg0 off n f)
    (bound : off + n ≤ Facts.load0Filesz) (i : Nat) (h : i < n) :
    virtualByte (BitVec.ofNat 64 (bias + (Facts.load0Vaddr + off)) + BitVec.ofNat 64 i) = f i := by
  rw [← BitVec.ofNat_add, Nat.add_assoc, Nat.add_assoc, ← e i h]
  exact ro_contents _ (by omega)

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
