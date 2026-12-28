/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Blocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.LengthStore
public import CertiFFI.Card.Walk.UnsignedField
public import CertiFFI.Card.Walk.ByteResult
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Frame

/-! Finish the outer SHA block. Its length is always 768 bits. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.OuterTail
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtHmacSha256Blocks
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

attribute [local simp] b22_g_171 b22_g_173 b22_g_174 b22_g_175 b22_g_176
  b22_g_177 b22_g_178 b22_g_179 b22_g_180 b22_g_181 b22_g_182 block22_out

theorem sp_eq : (block22_out base g sp fl V).sp = sp := rfl

theorem saved (i : Fin 31) (lo : 19 ≤ i.val) :
    (block22_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

theorem args :
    let t := block22_out base g sp fl V
    t.g[0] = sp + 8#64 ∧ t.g[1] = g[29] - 72#64 := by
  have get (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs (pcAt base 175) r sp 0#4) = r[29] := rfl
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get]
  <;> exact ⟨rfl,rfl⟩

private theorem off (a r : BitVec 5) :
    LoadStore.StrbImmU.offset ⟨0#12,a,r⟩ = 0#64 := by
  change LoadStore.StrbImmU.offset ⟨0#12,0#5,0#5⟩ = 0#64
  decide +kernel

private theorem inc (r : BitVec 5) :
    LoadStore.StrbImmPost.offset ⟨1#9,8#5,r⟩ = 1#64 := by
  change LoadStore.StrbImmPost.offset ⟨1#9,8#5,0#5⟩ = 1#64
  decide +kernel

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region


theorem access {E : Env} {s₀ : State} (marker : WriteOK E s₀ g[9] 1)
    (write : ∀ j, j < 8 → WriteOK E s₀ (g[8] + BitVec.ofNat 64 j) 1) :
    Block22Ok E s₀ base g sp fl V := by
  constructor <;> simp (disch := decide) [baseOf,read64,off,inc,BitVec.add_assoc]
  · exact marker
  · change WriteOK E s₀ g[8] 1
    simpa using write 0 (by decide)
  · exact write 1 (by decide)
  · exact write 2 (by decide)
  · exact write 3 (by decide)
  · exact write 4 (by decide)
  · exact write 5 (by decide)
  · exact write 6 (by decide)
  · exact write 7 (by decide)

private theorem movz (a : BitVec 2) (b : BitVec 16) (x : BitVec 32) :
    MoveWide.moveResult .MoveWideOp_Z a b x = MoveWide.moveResult .MoveWideOp_Z a b 0#32 := rfl

theorem stores :
    (block22_out base g sp fl V).V =
      LengthStore.put (Copy.put V g[9] 128#8) g[8] (lengthByte 32) 8 := by
  have marker : b22_V_172 base g sp fl V = Copy.put V g[9] 128#8 := by
    have eq : b22_V_172 base g sp fl V =
        Walk.patch V (baseOf (b22_g_171 base g sp fl V) sp 9#5 +
          LoadStore.StrbImmU.offset ⟨0#12,9#5,10#5⟩) 1
          (fun _ => lowByte (low (b22_g_171 base g sp fl V)[10])) :=
      storeByte V _ (b22_g_171 base g sp fl V) 10#5 (by decide)
    rw [eq]
    simp (disch := decide) [baseOf,read64,off,IsaWitness.Release.Export.KitL1.moveWideG,read,movz,Copy.put]
    <;> rfl
  have tail : b22_V_183 base g sp fl V =
      Walk.patch (b22_V_182 base g sp fl V) (baseOf (b22_g_182 base g sp fl V) sp 8#5 +
        LoadStore.StrbImmU.offset ⟨0#12,8#5,31#5⟩) 1 (fun _ => 0#8) :=
    zeroStore _ _ (b22_g_182 base g sp fl V)
  simp only [block22_out,tail,b22_V_182,b22_V_181,b22_V_180,b22_V_179,b22_V_178,b22_V_177,
    b22_V_174,marker,zeroStore]
  simp (disch := decide) only [storeByte,show (9#5).toNat = 9 from rfl]
  simp (disch := decide) [baseOf,read64,off,inc,BitVec.add_assoc,LengthStore.put,Copy.put,
    IsaWitness.Release.Export.KitL1.moveWideG,read,movz,lengthByte]
  <;> rfl

open CertiFFI.Programs.Signer.Function.Card.EcdsaSign KernelLayout

theorem buffer {a : BitVec 64} {b : Bytes 32} (buf : Buffer V a b)
    (zeros : ∀ i, 32 ≤ i → i < 56 → V (a + BitVec.ofNat 64 i) = some 0#8)
    (marker : g[9] = a + 32#64) (last : g[8] = a + 56#64) :
    Buffer (block22_out base g sp fl V).V a (Sha.buffer 64 (tailByte b.val)) := by
  have len := b.property
  have r : Buffer V a (rest b.val) := by
    intro i
    unfold rest
    rw [show ∀ f : Fin (b.val.size % 64) → UInt8, byte (Sha.buffer _ f) i = f i from
      fun f => Sha.buffer_get f i]
    have hi : i.val < 32 := by omega
    refine (buf ⟨i.val,hi⟩).trans ?_
    have zero : 64 * (b.val.size / 64) + i.val = i.val := by omega
    simp only [byte,zero]
  have h := mark (m := b.val) (Or.inl len) r (by rw [len]; exact zeros)
  rw [stores,marker,last]
  have k : b.val.size % 64 = 32 := by omega
  rw [k] at h
  apply finishBlock h (Or.inl len)
  · intro i hi
    apply LengthStore.putOther
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro j
    rw [BitVec.ofNat_add, ← BitVec.add_assoc,len]
    exact LengthStore.putRead _ _ _ 8 (by decide) j.val j.isLt

theorem frame {a : BitVec 64} (marker : g[9] = a + 32#64) (last : g[8] = a + 56#64)
    (q : BitVec 64) (away : 64 ≤ (q - a).toNat) :
    (block22_out base g sp fl V).V q = V q := by
  rw [stores,marker,last,LengthStore.putOther _ _ _ _ _ ?_,Copy.put_other _ _ ?_]
  all_goals
    try intro eq; rw [eq] at away
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at away ⊢
    omega

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.OuterTail
end
