/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitLength

/-! Messages to the two in-place K updates use identical layouts. -/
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


def Call.input (c : Call) (s : Rfc6979State) (tag : UInt8) := s.v.val.push tag ++ c.seed

theorem Call.size (c : Call) (s : Rfc6979State) (tag : UInt8) :
    (c.input s tag).size = c.length := by
  unfold Call.input Call.length Call.seed
  rw [ByteArray.size_append,ByteArray.size_push,s.v.property,Drbg.init_lengths]
  split <;> rfl

structure Update (c : Call) (s : Rfc6979State) (tag : UInt8) (t : StateSnap) : Prop
    extends Pair c s.k s.v t where
  result : t.g[0] = c.dst + 32#64
  keyArg : t.g[1] = c.dst + 32#64
  msgArg : t.g[2] = c.buf
  count : (low t.g[3]).toNat = c.length
  len : (low t.g[20]).toNat = c.length
  cursor : tag = 0 → t.g[21] = c.buf
  input : Seed.Segment t.V c.buf (c.input s tag)

variable {E : Env} {c : Call} {t u : StateSnap}

theorem makeInput (s : Rfc6979State) (tag : UInt8) (h : Prefix c s.k s.v t)
    (mem : u.V = Copy.put t.V (c.buf + 32#64) tag.toBitVec)
    (p : Pair c s.k s.v u) : Seed.Segment u.V c.buf (c.input s tag) := by
  have head : Seed.Segment u.V c.buf (s.v.val.push tag) := by
    apply Seed.Segment.push
    · apply Seed.segment
      intro i
      rw [mem,Copy.put_other _ _ (by bv_omega)]
      exact h.value i
    · rw [s.v.property,mem]
      exact Copy.put_same ..
  apply head.append
  rw [ByteArray.size_push,s.v.property]
  have body : Seed.Segment u.V (c.buf + 33#64) (c.key.val ++ (Drbg.reduceMsg c.msg).val) := by
    apply (Seed.segment p.key).append
    rw [c.key.property,BitVec.add_assoc]
    exact Seed.segment p.msg
  unfold Call.seed
  cases hd : c.data with
  | none => simpa only [Drbg.seed,ByteArray.append_empty] using body
  | some d =>
    simp only [Drbg.seed,ByteArray.append_empty]
    apply body.append
    rw [ByteArray.size_append,c.key.property,(Drbg.reduceMsg c.msg).property,BitVec.add_assoc]
    exact Seed.segment (p.data d hd)

theorem writeTag (start : Start E c) {k v : Bytes 32} (h : Pair c k v t)
    (sp : u.sp = t.sp) (dst : u.g[19] = t.g[19])
    (regs : ∀ i : Fin 31, 24 ≤ i.val → i.val < 29 → u.g[i.val] = t.g[i.val])
    {b : BitVec 8} (mem : u.V = Copy.put t.V (c.buf + 32#64) b) : Pair c k v u := by
  apply h.writePrefix start sp dst regs
  intro q far
  rw [mem]
  apply Copy.put_other
  intro eq
  rw [eq] at far
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far
  omega

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
