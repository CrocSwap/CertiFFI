/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryEnvelope
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCT0
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryWitness
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyDecode

/-! Address facts for the two signature imports. The caller places a status byte before
the signature, so the scalar import's two pair loads are unaligned for both halves.
Page containment is specialized to the deployed stack, not inferred from ABI alignment. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0VerifyPayload
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card.Walk.OpStep IsaWitness.Std
open Inner EntryCT0
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def source (a : CtSignArgs) (half : Fin 2) : BitVec 64 :=
  a.sp0 - 320#64 + 5#64 + BitVec.ofNat 64 (32 * half.val)

variable {a : CtSignArgs} {s : State} {es : EcdsaSpec} {ctx : Bytes 200}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {base : BitVec 64}
    {sig : Bytes 64} {v t : StateSnap} {d : V.Input}

theorem payload (sp : s.regs.SP_EL0 = a.sp0)
    (h : VerifyArgs ((entryCall s es ctx sk msg nd).inner base) sig v) :
    v.g[2] = a.sp0 - 320#64 + 5#64 := by
  rw [h.ptr,Inner.Call.sp,Envelope.innerSp,Envelope.Call.sp]
  change s.regs.SP_EL0 - 32#64 - 288#64 + 5#64 = _
  rw [sp]
  bv_omega

theorem first (sp : s.regs.SP_EL0 = a.sp0)
    (h : VerifyArgs ((entryCall s es ctx sk msg nd).inner base) sig v)
    (site : V.At19 s v d t) : t.g[1] = source a 0 := by
  rw [site.src,payload sp h]
  simp [source]

theorem second (sp : s.regs.SP_EL0 = a.sp0)
    (h : VerifyArgs ((entryCall s es ctx sk msg nd).inner base) sig v)
    (site : V.At28 s v d t) : t.g[1] = source a 1 := by
  rw [site.src,payload sp h]
  rfl

/-- Each pair load starts five bytes past an eight-byte boundary. -/
theorem residue (a : CtSignArgs) (half pair : Fin 2) :
    (source a half + BitVec.ofNat 64 (16 * pair.val)).toNat % 8 = 5 := by
  have := a.sp_align
  have := a.sp_room
  simp only [source,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem payloadByte (a : CtSignArgs) (half pair : Fin 2) (j : Nat) (hj : j < 16) :
    inRange (a.sp0 - 320#64 + 5#64) 64
      (source a half + BitVec.ofNat 64 (16 * pair.val) + BitVec.ofNat 64 j) := by
  refine ⟨32 * half.val + 16 * pair.val + j,by omega,?_⟩
  simp only [source,BitVec.ofNat_add,BitVec.add_assoc]

theorem privateByte (a : CtSignArgs) (half pair : Fin 2) (j : Nat) (hj : j < 16) :
    ctSignSecretVA a (source a half + BitVec.ofNat 64 (16 * pair.val) + BitVec.ofNat 64 j) := by
  refine .inr (.inr ⟨3813 + 32 * half.val + 16 * pair.val + j,by omega,?_⟩)
  simp only [source,BitVec.ofNat_add]
  bv_omega

theorem page (half pair : Fin 2) :
    let p := source witnessArgs half + BitVec.ofNat 64 (16 * pair.val)
    p.toNat + 16 ≤ 2^55 ∧ p.toNat % 4096 + 16 ≤ 4096 :=
  (by decide +kernel : ∀ h b : Fin 2,
    let p := source witnessArgs h + BitVec.ofNat 64 (16 * b.val)
    p.toNat + 16 ≤ 2^55 ∧ p.toNat % 4096 + 16 ≤ 4096) half pair

theorem samePage (half pair : Fin 2) (j : Nat) (hj : j < 16) :
    let p := source witnessArgs half + BitVec.ofNat 64 (16 * pair.val)
    (p + BitVec.ofNat 64 j).toNat / 4096 = p.toNat / 4096 := by
  intro p
  have h : p.toNat + 16 ≤ 2^55 ∧ p.toNat % 4096 + 16 ≤ 4096 := page half pair
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0VerifyPayload
end
