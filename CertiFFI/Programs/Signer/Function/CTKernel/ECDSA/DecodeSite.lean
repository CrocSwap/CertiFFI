/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prefix

public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Permissions
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.ScalarJoins

public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Bodies

/-! Use both results of the scalar decoder, including the returned overflow bit. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.Key
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open CertiFFI.Math.Limbs4

open SHA.Init.ScalarView Scalar.Math
open CertiFFI.Programs.Signer.Spec.Secp256k1

structure DecodeSite (E : Env) (base scalarBase : BitVec 64) : Prop where
  code : Gen.CtScFromBytesBlocks.CodeAt E scalarBase
  target : (Gen.CtScFromBytesBlocks.pcAt scalarBase 0).toNat < 2^55
  link : ∃ imm, Link E (pcAt base 13) (Gen.CtScFromBytesBlocks.pcAt scalarBase 0) imm

def Valid (c : Call) : Prop :=
  0 < Drbg.decode c.a.sk → Drbg.decode c.a.sk < Words.scalarModulus.toNat →
    c.es.secretValid c.a.sk = true

variable {E : Env} {base scalarBase : BitVec 64} {c : Call} {t u : StateSnap}

def fromKey (c : Call) := scFromBytes (SHA.Reduction.octets c.a.sk)

theorem meaning (v : Valid c) :
    ∃ ov, (fromKey c).2 = bit ov ∧
      (ov = false → (fromKey c).1.val ≠ 0 → c.es.secretValid c.a.sk = true) ∧
      (InRange c → ov = false ∧ (fromKey c).1.val ≠ 0) := by
  let b := SHA.Reduction.octets c.a.sk
  have flag := (scFromBytes_spec b).2.2
  have val := reduced b
  have input : be32ToNat b = Drbg.decode c.a.sk := SHA.Init.ScalarView.dec _
  rw [input,modulus] at flag val
  refine ⟨decide (Words.scalarModulus.toNat ≤ Drbg.decode c.a.sk),?_,?_,?_⟩
  · simpa [bit,fromKey,b] using flag
  · intro no nz
    have lt := Nat.lt_of_not_ge (of_decide_eq_false no)
    rw [Nat.mod_eq_of_lt lt] at val
    exact v (Nat.pos_of_ne_zero (fun h => nz (val.trans h))) lt
  · rintro ⟨lo,hi⟩
    rw [Nat.mod_eq_of_lt hi] at val
    exact ⟨decide_eq_false (Nat.not_le_of_lt hi),fun h => Nat.ne_of_gt lo (val.symm.trans h)⟩

theorem decodePost (h : DecodeArgs c t) (v : Valid c)
    (sp : u.sp = t.sp) (regs : ∀ i : Fin 31, 19 ≤ i.val → i.val < 30 → u.g[i.val] = t.g[i.val])
    (mem : u.V = store t.V (c.sp + 104#64) (fromKey c).1)
    (out : u.g[0] = (fromKey c).2) : Decoded c u := by
  obtain ⟨ov,flag,valid,accepts⟩ := meaning v
  refine ⟨_,ov,⟨⟨h.toStable.after ⟨sp,regs⟩ ?_,?_,(regs 23 (by decide) (by decide)).trans h.data⟩,
    ?_,valid,accepts⟩,out.trans flag⟩
  · intro q _ far
    rw [mem]
    apply same
    rw [h.sp] at far
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at far ⊢
    omega
  · exact (congrArg low (regs 22 (by decide) (by decide))).trans h.flag
  · rw [mem]; exact scalarAt _ _ _

theorem decodeCall (im : Image E base) (a : Start E c) (p : Permissions E c)
    (s : DecodeSite E base scalarBase) (v : Valid c) (h : DecodeArgs c t) :
    Contract E (pcAt base 13) (pcAt base 14) (atSnap c.s₀ t) (holds c.s₀ (Decoded c)) := by
  let z := linked (pcAt base 13) t
  have dst : z.g[0] = c.sp + 104#64 := by simp [z,linked,h.out]
  have src : z.g[1] = c.init.g[1] := by simp [z,linked,h.src]
  have rd : Reads c.s₀ c.init.g[1] := ⟨p.key.normal,p.key.low⟩
  have buf := h.toStable.keyBytes a
  rw [h.key] at buf
  have lo := rd.input buf 0 (by decide)
  have hi := rd.input buf 16 (by decide)
  rw [BitVec.add_zero] at lo
  have wr := p.locals.write 120 16 (by decide)
  have al : Mem.Store.isAligned (c.sp + BitVec.ofNat 64 120) 8 = true := p.locals.align8_at 15
  have addr : c.sp + BitVec.ofNat 64 120 = c.sp + 104#64 + 16#64 := by bv_omega
  rw [addr] at wr al
  obtain ⟨u,out,pres,sp,mem,run'⟩ := SHA.Init.ScalarView.fromBytes (s₀ := c.s₀)
    im.good im.det s.code z c.a.sk (c.sp + 104#64) dst (by rw [src]; exact lo)
    (by rw [src]; exact hi) (p.locals.write 104 16 (by decide)) (p.locals.align8_at 13) wr al
  have post : Decoded c u := by
    refine decodePost h v sp ?_ mem out
    intro j hj hi'
    simpa (disch := omega) [z,linked] using pres _ j.isLt hj
  obtain ⟨imm,bl⟩ := s.link
  have ret := s.code 40 (by decide)
  rw [show Gen.CtScFromBytes.words 40 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  have resume := im.code.1 14 (by decide +kernel)
  have small := im.low 14 (by decide)
  have eq : pcAt base 14 = pcAt base 13 + 4#64 := by unfold pcAt; bv_omega
  rw [eq] at resume small ⊢
  have before : BeforeRet z (Decoded c) u := ⟨pres 30 (by decide) (by decide),post⟩
  refine through im.good im.det bl (s.code 0 (by decide)) s.target ret resume small
    (establish run' before) (fun _ ok => ok) ?_
  rintro y ⟨x,ov,k,flag⟩
  exact ⟨x,ov,⟨⟨⟨k.sp,k.dst,k.msg,k.key,k.fp,k.regs,k.saved,k.frame⟩,k.flag,k.data⟩,
    k.bytes,k.valid,k.accepts⟩,flag⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.Key
end
