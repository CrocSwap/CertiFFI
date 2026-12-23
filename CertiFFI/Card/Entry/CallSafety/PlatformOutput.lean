/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformInverse
public import CertiFFI.Card.Entry.CallSafety.PlatformEntry

/-! A linked example can write a bounded window separated from all text.
The descriptors authorize page writes, but the run must stay in the declared
window. The checks concern the actual stored descriptors and translation. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false

def outputEnv (bytes : Page) (sites : List Nat) (ret : BitVec 64) (base size : Nat) : Env :=
  { imageEnv bytes sites ret with writes := fun q => base ≤ q.toNat ∧ q.toNat < base + size }

variable {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64}
variable {base size : Nat}

theorem outputSafe (ok : valid m bytes sites ret = true) (fit : base + size ≤ 2^48)
    (sep : ∀ i ∈ sites, i + 4 ≤ base ∨ base + size ≤ i) :
    (outputEnv bytes sites ret base size).Safe := by
  have h := safe ok
  refine ⟨h.region,h.miss,h.low,?_⟩
  rintro _ _ ⟨i,hi,rfl,rfl⟩ j hj ⟨y,⟨lo,up⟩,tag⟩
  change base ≤ y.toNat at lo
  change y.toNat < base + size at up
  have vi : i + 4 ≤ 2^48 := by
    have s := List.all_eq_true.mp ok i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at s
    exact s.1.1.1
  have eq : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat = i + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have same := (tagEq_iff_of_lt (by rw [eq]; omega) (by omega)).mp tag
  rw [same] at eq
  have := sep i hi
  omega

namespace Mapping

def canWrite (m : Mapping) (i : Nat) : Option Cfg → Bool
  | none => false
  | some c =>
    (okResult (translate c m.tableByte ⟨false,false,true,true⟩ (BitVec.ofNat 64 i))).isSome

def outputOK (m : Mapping) (base size : Nat) : Bool :=
  m.inverseOK && m.rangeOK base size &&
    (List.range size).all fun j => m.canWrite (base + j) (cfgAt SynCore.base 0#64)

variable [d : SynCore.Input]

private theorem writable {i : Nat} (entry : BitVec 64) (hi : ByteOK m i)
    (hw : m.canWrite i (cfgAt SynCore.base 0#64) = true) :
    (el0Write? (state m entry) (BitVec.ofNat 64 i)).isSome := by
  have fit := hi.fit
  have half : cfgAt (state m entry) (BitVec.ofNat 64 i) = cfgAt (state m entry) 0#64 :=
    SvebViewKeep.cfgAt_sameHalf (state m entry) _ _ (by
      simp only [BitVec.getLsbD_ofNat]
      simp [Nat.testBit_lt_two_pow (show i < 2 ^ 55 by omega)])
  rw [← cfg (d := d) m entry, ← half] at hw
  unfold el0Write?
  rcases hc : cfgAt (state m entry) (BitVec.ofNat 64 i) with _ | c
  · rw [hc] at hw; cases hw
  rw [hc] at hw
  simp only [Option.bind_eq_bind, Option.bind_some, walk hi.valid hc]
  exact hw

theorem outputWindow (entry : BitVec 64) (ok : m.outputOK base size = true)
    (a n : Nat) (lo : base ≤ a) (hi : a + n ≤ base + size) :
    WriteNormalOK (outputEnv bytes sites ret base size) (state m entry) (BitVec.ofNat 64 a) n := by
  simp only [outputOK, Bool.and_eq_true, List.all_eq_true] at ok
  have fit := ok.1.2
  simp only [rangeOK, Bool.and_eq_true, decide_eq_true_eq] at fit
  have low : (BitVec.ofNat 64 a).toNat + n ≤ 2^55 := by rw [BitVec.toNat_ofNat]; omega
  have byte : ∀ j < n, ByteOK m (a + j) := by
    intro j hj
    have h := byteOfRange ok.1.2 (a + j - base) (by omega)
    rwa [Nat.add_sub_of_le (by omega : base ≤ a + j)] at h
  refine ⟨⟨⟨?_, ?_, low⟩, ?_⟩, ?_⟩
  · rw [reset]
    exact noAlias ok.1.1 entry _ _ low
  · intro j hj
    rw [reset, ← BitVec.ofNat_add]
    apply writable entry (byte j hj)
    have h := ok.2 (a + j - base) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le (by omega : base ≤ a + j)] at h
  · rintro q ⟨j,hj,tag⟩
    refine ⟨_,?_,tag⟩
    change base ≤ (BitVec.ofNat 64 a + BitVec.ofNat 64 j).toNat ∧
      (BitVec.ofNat 64 a + BitVec.ofNat 64 j).toNat < base + size
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [reset, ← BitVec.ofNat_add]
    exact (byte j hj).normal entry

end Mapping
end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
