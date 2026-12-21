/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.TableBridge

/-! Match the two field elements and the infinity flag of a 72-byte row. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card.Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open EC FE IsaWitness.Std IsaWitness.Std.Translate

def wordMatches (bytes : Nat → BitVec 8) (off : Nat) (w : BitVec 64) : Bool :=
  (List.range 8).all fun j => decide (bytes (off + j) = w.extractLsb' (8 * j) 8)

def rowMatches (p : GeVal) (f g : Nat → BitVec 8) : Bool :=
  wordMatches f 0 p.x.d0 && wordMatches f 8 p.x.d1 &&
  wordMatches f 16 p.x.d2 && wordMatches f 24 p.x.d3 &&
  wordMatches f 32 p.y.d0 && wordMatches f 40 p.y.d1 &&
  wordMatches f 48 p.y.d2 && wordMatches f 56 p.y.d3 &&
  wordMatches g 0 p.inf

theorem wordOfMatch {s : State} {q : BitVec 64} {f : Nat → BitVec 8}
    {off n : Nat} {w : BitVec 64}
    (read : ∀ i, i < n → el0ReadByte? s (q + BitVec.ofNat 64 i) = some (f i))
    (fit : off + 8 ≤ n) (ok : wordMatches f off w = true) :
    Word64At s (q + BitVec.ofNat 64 off) w := by
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add,read _ (by omega)]
  exact congrArg some (of_decide_eq_true (List.all_eq_true.mp ok j (List.mem_range.mpr hj)))

theorem rowOfMatch {s : State} {q : BitVec 64} {p : GeVal} {f g : Nat → BitVec 8}
    (read : ∀ i, i < 64 → el0ReadByte? s (q + BitVec.ofNat 64 i) = some (f i))
    (flag : ∀ i, i < 8 → el0ReadByte? s (q + 64#64 + BitVec.ofNat 64 i) = some (g i))
    (ok : rowMatches p f g = true) : GeMemAt s q p := by
  simp only [rowMatches,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,h⟩,i⟩,j⟩,k⟩ := ok
  refine ⟨⟨?_,wordOfMatch read (by decide) b,wordOfMatch read (by decide) c,
    wordOfMatch read (by decide) d⟩,⟨wordOfMatch read (by decide) e,?_,?_,?_⟩,?_⟩
  · simpa using wordOfMatch read (by decide) a
  · rw [BitVec.add_assoc]; exact wordOfMatch read (by decide) h
  · rw [BitVec.add_assoc]; exact wordOfMatch read (by decide) i
  · rw [BitVec.add_assoc]; exact wordOfMatch read (by decide) j
  · simpa using wordOfMatch flag (by decide) k

def rowAt (mem : BitVec 64 → BitVec 8) (q : BitVec 64) (p : GeVal) : Prop :=
  ∀ s : State, (∀ i, i < 72 → el0ReadByte? s (q + BitVec.ofNat 64 i) =
    some (mem (q + BitVec.ofNat 64 i))) → GeMemAt s q p

theorem selectedRow {mem : BitVec 64 → BitVec 8} {q a b : BitVec 64} {p : GeVal}
    {f g : Nat → BitVec 8}
    (point : ∀ i, i < 64 → mem (a + BitVec.ofNat 64 i) = f i)
    (flag : ∀ i, i < 8 → mem (b + BitVec.ofNat 64 i) = g i)
    (atPoint : q = a) (atFlag : q + 64#64 = b) (ok : rowMatches p f g = true) :
    rowAt mem q p := by
  intro s live
  apply rowOfMatch _ _ ok
  · intro i hi
    rw [live i (by omega),atPoint,point i hi]
  · intro i hi
    have eq : q + 64#64 + BitVec.ofNat 64 i = q + BitVec.ofNat 64 (64 + i) := by
      rw [BitVec.ofNat_add,BitVec.add_assoc]
    rw [eq,live _ (by omega),← eq,atFlag,flag i hi]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
