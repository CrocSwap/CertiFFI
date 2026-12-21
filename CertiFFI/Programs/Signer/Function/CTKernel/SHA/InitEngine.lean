/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.HmacSite
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitTag

/-! Preservation across the four nested HMAC calls. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def CallAt (E : Env) (base : BitVec 64) (i : Nat) :=
  ∃ imm, Link E (pcAt base i) (Gen.CtHmacSha256Blocks.pcAt base 0) imm

structure Engine (E : Env) (base : BitVec 64) (c : Call) : Prop where
  site : Hmac.Site E c.s₀ base c.ref c.ptr c.keys
  table : ∀ i, i < 256 → c.beyond (c.ptr + BitVec.ofNat 64 i) ∧
    68 ≤ (c.ptr + BitVec.ofNat 64 i - c.dst).toNat
  update : Hmac.Access E c.s₀ c.ref (c.dst + 32#64) (c.dst + 32#64) c.buf c.length
  generate : Hmac.Access E c.s₀ c.ref c.dst (c.dst + 32#64) c.dst 32
  first : CallAt E base 57
  second : CallAt E base 63
  third : CallAt E base 75
  last : CallAt E base 80

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem nested (q : BitVec 64) (out : c.beyond q) : Hmac.Beyond c.ref q := by
  unfold Call.beyond at out
  unfold Hmac.Beyond Hmac.stack Call.ref
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at out ⊢
  omega

structure Result (c : Call) (t : StateSnap) (d : Bytes 32) (u : StateSnap) : Prop
    extends Material c u where
  digest : Buffer u.V t.g[0] d
  regs' : ∀ i : Fin 31, 19 ≤ i.val → i.val < 30 → u.g[i.val] = t.g[i.val]
  same : ∀ q, c.beyond q → 32 ≤ (q - t.g[0]).toNat → u.V q = t.V q

variable {k : Bytes 32} {m : ByteArray}

theorem result (start : Start E c) (h : Material c t) (len : Hmac.Length m.size)
    (dst : t.g[0] = c.dst ∨ t.g[0] = c.dst + 32#64)
    (post : Hmac.ResultOf c.ref t k m u) :
    Result c t (Hmac.mac k m) u := by
  have r := post.regs
  have far (q : BitVec 64) (sep : 68 ≤ (q - c.dst).toNat) : 32 ≤ (q - t.g[0]).toNat := by
    rcases dst with e|e <;> rw [e] <;>
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at sep ⊢ <;> omega
  have localMem (q : BitVec 64) (near : (q - c.sp).toNat < 240) : u.V q = t.V q := by
    apply post.frame
    · unfold Hmac.Beyond Hmac.stack Call.ref
      simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at near ⊢
      omega
    · exact far q (start.apart q near)
  refine ⟨⟨⟨post.sp,(r 19 (by decide) (by decide)).trans h.dst,
    fun i lo hi => (r i (by omega) (by omega)).trans (h.regs i lo hi),?_,
    fun q out sep => (post.frame q (nested q out) (far q sep)).trans (h.frame q out sep)⟩,
    ?_,?_,?_⟩,?_,r,fun q out => post.frame q (nested q out)⟩
  · apply h.saved.transfer
    intro i lo hi
    apply localMem
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro i
    refine (localMem _ ?_).trans (h.key i)
    unfold Call.buf
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro i
    refine (localMem _ ?_).trans (h.msg i)
    unfold Call.buf
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro d hd i
    refine (localMem _ ?_).trans (h.data d hd i)
    unfold Call.buf
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · unfold Hmac.mac
    rw [Hmac.two_calls k m len]
    exact post.data

theorem mac (im : Image E base) (start : Start E c) (eng : Engine E base c)
    (i : Nat) (hi : i+1 < Gen.CtRfc6979Init.count) (site : CallAt E base i)
    (h : Material c t) (dst : t.g[0] = c.dst ∨ t.g[0] = c.dst + 32#64)
    (a : Hmac.Access E c.s₀ c.ref t.g[0] t.g[1] t.g[2] m.size)
    (key : Buffer t.V t.g[1] k) (msg : Seed.Segment t.V t.g[2] m)
    (n : (low t.g[3]).toNat = m.size) (len : Hmac.Length m.size) :
    Contract E (pcAt base i) (pcAt base (i+1)) (atSnap c.s₀ t)
      (holds c.s₀ (Result c t (Hmac.mac k m))) := by
  obtain ⟨imm,link⟩ := site
  obtain ⟨w,resume⟩ := im.code.2 _ hi
  have low := im.low _ hi
  have next : pcAt base (i+1) = pcAt base i + 4#64 := by
    unfold pcAt
    rw [Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [next] at resume low ⊢
  have buf : Buffer t.V t.g[2] (⟨m,rfl⟩ : Bytes m.size) := fun j => msg j.val j.isLt
  refine Contract.conseq (fun _ p => p) (eng.site.run (t := t) link resume low h.sp
    (fun j hj => h.frame _ (eng.table j hj).1 (eng.table j hj).2) a key buf n len) ?_
  rintro _ ⟨z,post,snap⟩
  exact ⟨z,result start h len dst post,snap⟩


end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
