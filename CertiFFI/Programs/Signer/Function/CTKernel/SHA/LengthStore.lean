/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Blocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Tail
public import CertiFFI.Card.Walk.UnsignedField
public import CertiFFI.Card.Walk.ByteResult
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Frame

/-! Eight length bytes for the HMAC inner digest and initialization of the outer hash. -/
open IsaWitness.Release.Export.Walk.WordResult (shiftRight)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.LengthStore
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtHmacSha256Blocks
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

attribute [local simp] block16_out
  b16_g_91 b16_g_92 b16_g_93 b16_g_94 b16_g_95 b16_g_96 b16_g_97 b16_g_98 b16_g_99
  b16_g_100 b16_g_101 b16_g_102 b16_g_103 b16_g_104 b16_g_105 b16_g_106 b16_g_107
  b16_g_108 b16_g_109 b16_g_110 b16_g_111 b16_g_112 b16_g_113 b16_g_114 b16_g_115
  b16_g_116 b16_g_117 b16_g_118 b16_g_119

def bits (g : Vector (BitVec 64) 31) := (low g[21]).setWidth 64 <<< (3 : Nat)

theorem first :
    (b16_g_91 base g sp fl V)[8] = bits g := by
  simp only [b16_g_91, Vector.getElem_setIfInBounds_self]
  unfold bits
  rw [← show IsaWitness.Release.Export.KitL1.rd64G 21#5 g = g[21] from read64 g 21#5 (by decide)]
  refine insertZero g _ _ _ 21#5 3 rfl (by decide) (by decide) rfl ?_ ?_ <;> apply BitVec.eq_of_toNat_eq <;> decide +kernel

theorem plus :
    (b16_g_96 base g sp fl V)[9] = bits g + 512#64 := by
  have get (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 8#5 (snapRegs (pcAt base 95) r sp 0#4) = r[8] := rfl
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get,-b16_g_91]
  exact congrArg (· + 512#64) (first base g sp fl V)

theorem shift32 :
    (b16_g_97 base g sp fl V)[10] = (bits g + 512#64) >>> (32 : Nat) := by
  simp only [b16_g_97,Vector.getElem_setIfInBounds_self]
  refine Eq.trans (shiftRight (b16_g_96 base g sp fl V) _ _ _ 9#5 32 rfl (by decide)
    rfl ?_ ?_) ?_
  · apply BitVec.eq_of_toNat_eq <;> decide +kernel
  · apply BitVec.eq_of_toNat_eq <;> decide +kernel
  rw [read64 _ _ (by decide)]
  apply congrArg (fun x : BitVec 64 => x >>> (32 : Nat))
  exact plus base g sp fl V

theorem shift24 :
    (b16_g_108 base g sp fl V)[10] = (bits g + 512#64) >>> (24 : Nat) := by
  simp only [b16_g_108,Vector.getElem_setIfInBounds_self]
  refine Eq.trans (shiftRight (b16_g_107 base g sp fl V) _ _ _ 9#5 24 rfl (by decide)
    rfl ?_ ?_) ?_
  · apply BitVec.eq_of_toNat_eq <;> decide +kernel
  · apply BitVec.eq_of_toNat_eq <;> decide +kernel
  rw [read64 _ _ (by decide)]
  apply congrArg (fun x : BitVec 64 => x >>> (24 : Nat))
  simp [-b16_g_96]
  exact plus base g sp fl V

theorem shift16 :
    (b16_g_112 base g sp fl V)[10] = (bits g + 512#64) >>> (16 : Nat) := by
  simp only [b16_g_112,Vector.getElem_setIfInBounds_self]
  refine Eq.trans (shiftRight (b16_g_111 base g sp fl V) _ _ _ 9#5 16 rfl (by decide)
    rfl ?_ ?_) ?_
  · apply BitVec.eq_of_toNat_eq <;> decide +kernel
  · apply BitVec.eq_of_toNat_eq <;> decide +kernel
  rw [read64 _ _ (by decide)]
  apply congrArg (fun x : BitVec 64 => x >>> (16 : Nat))
  simp [-b16_g_96]
  exact plus base g sp fl V

theorem shift8 :
    (b16_g_113 base g sp fl V)[9] = (bits g + 512#64) >>> (8 : Nat) := by
  simp only [b16_g_113,Vector.getElem_setIfInBounds_self]
  refine Eq.trans (shiftRight (b16_g_112 base g sp fl V) _ _ _ 9#5 8 rfl (by decide)
    rfl ?_ ?_) ?_
  · apply BitVec.eq_of_toNat_eq <;> decide +kernel
  · apply BitVec.eq_of_toNat_eq <;> decide +kernel
  rw [read64 _ _ (by decide)]
  apply congrArg (fun x : BitVec 64 => x >>> (8 : Nat))
  simp [-b16_g_96]
  exact plus base g sp fl V

def put (v : Walk.Bytes) (a : BitVec 64) (f : Nat → BitVec 8) : Nat → Walk.Bytes
  | 0 => v
  | n+1 => Copy.put (put v a f n) (a + BitVec.ofNat 64 n) (f n)

theorem putOther (v : Walk.Bytes) (a : BitVec 64) (f : Nat → BitVec 8) (n : Nat)
    (q : BitVec 64) (outside : n ≤ (q - a).toNat) : put v a f n q = v q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [put, Copy.put_other _ _ ?_, ih (by omega)]
    intro e
    rw [e] at outside
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at outside
    omega

theorem putRead (v : Walk.Bytes) (a : BitVec 64) (f : Nat → BitVec 8) (n : Nat)
    (bound : n ≤ 8) (i : Nat) (hi : i < n) :
    put v a f n (a + BitVec.ofNat 64 i) = some (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [put]
    by_cases e : i = n
    · subst i
      exact Copy.put_same ..
    · rw [Copy.put_other _ _ ?_,ih (by omega) (by omega)]
      intro eq
      have := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
      omega

private theorem off :
    LoadStore.StrbImmU.offset ⟨0#12,23#5,8#5⟩ = 0#64 := by decide +kernel

private theorem inc (r : BitVec 5) :
    LoadStore.StrbImmPost.offset ⟨1#9,23#5,r⟩ = 1#64 := by
  change LoadStore.StrbImmPost.offset ⟨1#9,23#5,0#5⟩ = 1#64
  decide +kernel

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region

theorem access {E : Env} {s₀ : State} (write : ∀ j, j < 8 →
    WriteOK E s₀ (g[23] + BitVec.ofNat 64 j) 1) :
    Block16Ok E s₀ base g sp fl V := by
  constructor <;> simp (disch := decide) [baseOf,read64,off,inc,BitVec.add_assoc]
  · change WriteOK E s₀ g[23] 1
    simpa using write 0 (by decide)
  · exact write 1 (by decide)
  · exact write 2 (by decide)
  · exact write 3 (by decide)
  · exact write 4 (by decide)
  · exact write 5 (by decide)
  · exact write 6 (by decide)
  · exact write 7 (by decide)

def encoded (x : BitVec 64) (i : Nat) : BitVec 8 :=
  match i with
  | 3 => lowByte (low ((x + 512#64) >>> (32 : Nat)))
  | 4 => lowByte (low ((x + 512#64) >>> (24 : Nat)))
  | 5 => lowByte (low ((x + 512#64) >>> (16 : Nat)))
  | 6 => lowByte (low ((x + 512#64) >>> (8 : Nat)))
  | 7 => lowByte (low x)
  | _ => 0#8

theorem encoded_eq (len : Length (low g[21]).toNat) (j : Fin 8) :
    encoded (bits g) j.val = lengthByte (low g[21]).toNat j.val := by
  unfold bits
  generalize low g[21] = x at len ⊢
  have eq : BitVec.ofNat 32 x.toNat = x := by simp
  revert j
  rcases len with h|h|h|h <;> rw [← eq, h] <;> decide +kernel

theorem stores :
    (block16_out base g sp fl V).V = put V g[23] (encoded (bits g)) 8 := by
  have d3 : lowByte (low (b16_g_106 base g sp fl V)[10]) = encoded (bits g) 3 := by
    simp [-b16_g_97]
    exact congrArg (fun x => lowByte (low x)) (shift32 base g sp fl V)
  have d4 : lowByte (low (b16_g_110 base g sp fl V)[10]) = encoded (bits g) 4 := by
    simp [-b16_g_108]
    exact congrArg (fun x => lowByte (low x)) (shift24 base g sp fl V)
  have d5 : lowByte (low (b16_g_114 base g sp fl V)[10]) = encoded (bits g) 5 := by
    simp [-b16_g_112]
    exact congrArg (fun x => lowByte (low x)) (shift16 base g sp fl V)
  have d6 : lowByte (low (b16_g_118 base g sp fl V)[9]) = encoded (bits g) 6 := by
    simp [-b16_g_113]
    exact congrArg (fun x => lowByte (low x)) (shift8 base g sp fl V)
  have d7 : lowByte (low (b16_g_119 base g sp fl V)[8]) = encoded (bits g) 7 := by
    simp [-b16_g_91]
    exact congrArg (fun x => lowByte (low x)) (first base g sp fl V)
  have tail : b16_V_120 base g sp fl V =
      Walk.patch (b16_V_119 base g sp fl V) (baseOf (b16_g_119 base g sp fl V) sp 23#5 +
        LoadStore.StrbImmU.offset ⟨0#12,23#5,8#5⟩) 1
        (fun _ => lowByte (low (b16_g_119 base g sp fl V)[8])) :=
    storeByte (b16_V_119 base g sp fl V) _ (b16_g_119 base g sp fl V) 8#5 (by decide)
  simp only [block16_out,tail,b16_V_119,b16_V_115,b16_V_111,b16_V_107,
    b16_V_103,b16_V_99,b16_V_95,zeroStore]
  simp (disch := decide) only [storeByte, show (10#5).toNat = 10 from rfl,
    show (9#5).toNat = 9 from rfl]
  rw [d3,d4,d5,d6,d7]
  simp (disch := decide) [baseOf,read64,off,inc,BitVec.add_assoc,put,Copy.put]
  <;> rfl

theorem args :
    let t := block16_out base g sp fl V
    t.g[0] = sp + 8#64 ∧ t.g[1] = g[29] - 72#64 := by
  have get (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs (pcAt base 104) r sp 0#4) = r[29] := rfl
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get]
  <;> exact ⟨rfl,rfl⟩

theorem saved (r : Fin 31) (lo : 19 ≤ r.val) (range : r.val ≤ 20 ∨ 29 ≤ r.val) :
    (block16_out base g sp fl V).g[r.val] = g[r.val] := by
  simp (disch := omega)

structure Constants (r : Vector (BitVec 64) 31) : Prop where
  word0 : low r[26] = 0x6a09e667#32
  word2 : low r[21] = 0x3c6ef372#32
  word3 : low r[24] = 0xa54ff53a#32
  word4 : low r[27] = 0x510e527f#32
  word5 : low r[22] = 0x9b05688c#32
  word6 : low r[28] = 0x1f83d9ab#32
  word7 : low r[25] = 0x5be0cd19#32

private theorem movz (a : BitVec 2) (b : BitVec 16) (x : BitVec 32) :
    MoveWide.moveResult .MoveWideOp_Z a b x = MoveWide.moveResult .MoveWideOp_Z a b 0#32 := by
  rfl

theorem constants : Constants (block16_out base g sp fl V).g := by
  constructor <;> simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG, read, movz] <;> decide +kernel

theorem buffer {m : ByteArray} {a : BitVec 64} (h : Filled m V a)
    (len : Length m.size) (cnt : (low g[21]).toNat = m.size)
    (endPtr : g[23] = a + 56#64) :
    Buffer (block16_out base g sp fl V).V a
      (CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Sha.buffer 64 (tailByte m)) := by
  rw [stores,endPtr]
  apply finishBlock h len
  · intro i hi
    apply putOther
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro j
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    refine (putRead V (a + 56#64) (encoded (bits g)) 8 (by decide) j.val j.isLt).trans ?_
    rw [encoded_eq g (by rw [cnt]; exact len),cnt]

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.LengthStore
end
