/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextTag

/-! HMAC calls write either the first or second half of the RFC6979 state.
Both are outside the nested frames, including the saved registers of the caller. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtRfc6979NextBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

def CallAt (E : Env) (base : BitVec 64) (i : Nat) :=
  ∃ imm, Link E (pcAt base i) (Gen.CtHmacSha256Blocks.pcAt base 0) imm

structure Engine (E : Env) (base : BitVec 64) (c : Call) : Prop where
  site : Hmac.Site E c.s₀ base c.ref c.ptr c.keys
  table : ∀ i, i < 256 → c.beyond (c.ptr + BitVec.ofNat 64 i) ∧
    64 ≤ (c.ptr + BitVec.ofNat 64 i - c.src).toNat
  update : Hmac.Access E c.s₀ c.ref (c.src + 32#64) (c.src + 32#64) (c.sp + 15#64) 33
  generate : Hmac.Access E c.s₀ c.ref c.src (c.src + 32#64) c.src 32
  first : CallAt E base 21
  second : CallAt E base 26
  last : CallAt E base 32

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem nested (q : BitVec 64) (out : c.beyond q) : Hmac.Beyond c.ref q := by
  unfold Call.beyond at out
  unfold Hmac.Beyond Hmac.stack Call.ref
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at out ⊢
  omega

structure Result (c : Call) (t : StateSnap) (d : Bytes 32) (u : StateSnap) : Prop
    extends Live c u where
  data : Buffer u.V t.g[0] d
  regs' : ∀ i : Fin 31, 19 ≤ i.val → i.val < 30 → u.g[i.val] = t.g[i.val]
  same : ∀ q, c.beyond q → 32 ≤ (q - t.g[0]).toNat → u.V q = t.V q

variable {k : Bytes 32} {m : ByteArray}

theorem result (start : Start E c) (h : Live c t) (len : Hmac.Length m.size)
    (dst : t.g[0] = c.src ∨ t.g[0] = c.src + 32#64)
    (post : Hmac.ResultOf c.ref t k m u) :
    Result c t (Hmac.mac k m) u := by
  have r := post.regs
  have frame (q : BitVec 64) (out : c.beyond q) (far : 64 ≤ (q - c.src).toNat) :
      u.V q = c.init.V q := by
    refine (post.frame q (nested q out) ?_).trans (h.outside q out far)
    rcases dst with e|e <;> rw [e] <;>
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far ⊢ <;> omega
  refine ⟨⟨⟨post.sp,(r 19 (by decide) (by decide)).trans h.src,
    fun i lo hi => (r i (by omega) (by omega)).trans (h.regs i lo hi),?_,
    fun q out far _ => frame q out far⟩,
    (r 20 (by decide) (by decide)).trans h.dst,frame⟩,?_,r,
    fun q out => post.frame q (nested q out)⟩
  · apply h.saved.transfer
    intro i lo hi
    apply post.frame
    · unfold Hmac.Beyond Hmac.stack Call.ref
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    · apply Classical.byContradiction
      intro bad
      let j := (c.sp + BitVec.ofNat 64 i - t.g[0]).toNat
      have hj : j < 32 := Nat.lt_of_not_ge bad
      have eq : t.g[0] + BitVec.ofNat 64 j = c.sp + BitVec.ofNat 64 i := by
        unfold j
        rw [BitVec.ofNat_toNat]
        bv_omega
      have far : c.beyond (t.g[0] + BitVec.ofNat 64 j) := by
        rcases dst with e|e
        · rw [e]
          exact start.sep j (by omega)
        · rw [e,BitVec.add_assoc,← BitVec.ofNat_add]
          exact start.sep _ (by omega)
      rw [eq] at far
      unfold Call.beyond at far
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far
      omega
  · unfold Hmac.mac
    rw [Hmac.two_calls k m len]
    exact post.data

theorem mac (im : Image E base) (start : Start E c) (eng : Engine E base c)
    (i : Nat) (hi : i+1 < Gen.CtRfc6979Next.count) (site : CallAt E base i)
    (h : Live c t) (dst : t.g[0] = c.src ∨ t.g[0] = c.src + 32#64)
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
    (fun j hj => h.outside _ (eng.table j hj).1 (eng.table j hj).2) a key buf n len) ?_
  rintro _ ⟨z,post,snap⟩
  exact ⟨z,result start h len dst post,snap⟩

def Call.newKey (c : Call) := Hmac.mac c.state.k c.message

theorem first (im : Image E base) (start : Start E c) (eng : Engine E base c) :
    Contract E (pcAt base 21) (pcAt base 22) (holds c.s₀ (Update c))
      (holds c.s₀ (Pair c c.newKey c.state.v)) := by
  apply fromHolds
  intro v h
  refine Contract.conseq (fun _ p => p) (mac im start eng 21 (by decide) eng.first h.toLive
    (.inr h.result) (k := c.state.k) (m := c.message) ?_ ?_ ?_ h.count (.inr (.inl c.size))) ?_
  · rw [h.result,h.key,h.msg,c.size]
    exact eng.update
  · rw [h.key]
    exact h.k
  · rw [h.msg]
    exact h.data
  · rintro _ ⟨z,post,snap⟩
    refine ⟨z,⟨post.toLive,?_,?_⟩,snap⟩
    · intro j
      refine (post.same _ (start.sep j.val (by omega)) ?_).trans (h.v j)
      rw [h.result]
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    · rw [← h.result]
      exact post.data

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
end
