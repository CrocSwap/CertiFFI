/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitEngine

/-! One in-place update of K followed by one of V. Only the first pair needs a second copy. -/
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


def Call.step (c : Call) (s : Rfc6979State) (tag : UInt8) := Hmac.rekey s tag c.seed

structure KeyDone (c : Call) (s : Rfc6979State) (tag : UInt8) (t : StateSnap) : Prop
    extends Pair c (c.step s tag).k s.v t where
  len : (low t.g[20]).toNat = c.length
  cursor : tag = 0 → t.g[21] = c.buf

structure Generate (c : Call) (s : Rfc6979State) (tag : UInt8) (t : StateSnap) : Prop
    extends KeyDone c s tag t where
  result : t.g[0] = c.dst
  keyArg : t.g[1] = c.dst + 32#64
  msgArg : t.g[2] = c.dst
  count : (low t.g[3]).toNat = 32
  size : tag = 0 → (t.g[22].setWidth 32).toNat = 32

structure Updated (c : Call) (s : Rfc6979State) (tag : UInt8) (t : StateSnap) : Prop
    extends Pair c (c.step s tag).k (c.step s tag).v t where
  len : (low t.g[20]).toNat = c.length
  cursor : tag = 0 → t.g[21] = c.buf
  size : tag = 0 → (t.g[22].setWidth 32).toNat = 32

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem keepRetry {k v d : Bytes 32} (start : Start E c) (h : Pair c k v t)
    (dst : t.g[0] = c.dst ∨ t.g[0] = c.dst + 32#64) (p : Result c t d u) :
    Retry.WordAt u.V c.dst false := by
  intro j hj
  refine (p.same _ ?_ ?_).trans (h.retry j hj)
  · rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact start.dstSep _ (by omega)
  · rcases dst with e|e <;> rw [e] <;>
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] <;> omega

theorem keyCall (im : Image E base) (start : Start E c) (eng : Engine E base c)
    (i : Nat) (hi : i+1 < Gen.CtRfc6979Init.count) (site : CallAt E base i)
    (s : Rfc6979State) (tag : UInt8) :
    Contract E (pcAt base i) (pcAt base (i+1)) (holds c.s₀ (Update c s tag))
      (holds c.s₀ (KeyDone c s tag)) := by
  apply fromHolds
  intro v h
  refine Contract.conseq (fun _ p => p) (mac im start eng i hi site h.toMaterial
    (.inr h.result) (k := s.k) (m := c.input s tag) ?_ ?_ ?_ (h.count.trans (c.size s tag).symm) ?_) ?_
  · rw [h.result,h.keyArg,h.msgArg,c.size]
    exact eng.update
  · rw [h.keyArg]; exact h.mac
  · rw [h.msgArg]; exact h.input
  · rw [c.size,Call.length]
    unfold Hmac.Length
    split <;> decide
  · rintro _ ⟨z,p,snap⟩
    refine ⟨z,⟨⟨p.toMaterial,?_,?_,keepRetry start h.toPair (.inr h.result) p⟩,
      ?_,fun e => (p.regs' 21 (by decide) (by decide)).trans (h.cursor e)⟩,snap⟩
    · intro j
      refine (p.same _ (start.dstSep j.val (by omega)) ?_).trans (h.val j)
      rw [h.result]
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    · rw [← h.result]; exact p.digest
    · rw [show z.g[20] = v.g[20] from p.regs' 20 (by decide) (by decide)]
      exact h.len

theorem valueCall (im : Image E base) (start : Start E c) (eng : Engine E base c)
    (i : Nat) (hi : i+1 < Gen.CtRfc6979Init.count) (site : CallAt E base i)
    (s : Rfc6979State) (tag : UInt8) :
    Contract E (pcAt base i) (pcAt base (i+1)) (holds c.s₀ (Generate c s tag))
      (holds c.s₀ (Updated c s tag)) := by
  apply fromHolds
  intro v h
  refine Contract.conseq (fun _ p => p) (mac im start eng i hi site h.toMaterial
    (.inl h.result) (k := (c.step s tag).k) (m := s.v.val) ?_ ?_ ?_
    (h.count.trans s.v.property.symm) (.inl s.v.property)) ?_
  · rw [h.result,h.keyArg,h.msgArg,s.v.property]
    exact eng.generate
  · rw [h.keyArg]; exact h.mac
  · rw [h.msgArg]; exact Seed.segment h.val
  · rintro _ ⟨z,p,snap⟩
    refine ⟨z,⟨⟨p.toMaterial,?_,?_,keepRetry start h.toPair (.inl h.result) p⟩,
      ?_,fun e => (p.regs' 21 (by decide) (by decide)).trans (h.cursor e),?_⟩,snap⟩
    · rw [← h.result]; exact p.digest
    · intro j
      refine (p.same _ ?_ ?_).trans (h.mac j)
      · rw [BitVec.add_assoc,← BitVec.ofNat_add]
        exact start.dstSep _ (by omega)
      · rw [h.result]
        simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
        omega
    · rw [show z.g[20] = v.g[20] from p.regs' 20 (by decide) (by decide)]
      exact h.len
    · rw [show z.g[22] = v.g[22] from p.regs' 22 (by decide) (by decide)]
      exact h.size

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
