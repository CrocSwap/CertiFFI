/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Padding
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.LengthStore
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Digest

/-! From the HMAC tail buffer through the last inner compression. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open Padding
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

structure Primed (s₀ : State) (init t : StateSnap) : Prop extends Stable s₀ init t where
  keyPtr : t.g[20] = init.g[1]
  constants : LengthStore.Constants t.g

structure LastBlock (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Primed s₀ init t where
  dstPtr : t.g[0] = stack init + 8#64
  srcPtr : t.g[1] = addr init
  state : Buffer t.V t.g[0] (Sha.nativeState (chain key m))
  input : Buffer t.V t.g[1] (Sha.buffer 64 (tailByte m))

structure HasInner (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Primed s₀ init t where
  digest : Buffer t.V (stack init + 8#64) (Sha.nativeState (finalState (keyBlock key 0x36) m))

variable {E : Env} {s₀ : State} {init t u : StateSnap} {base ptr : BitVec 64} {keys : View}
  {key : Bytes 32} {m : ByteArray}

private theorem sp_eq (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Walk.Bytes) :
    (block16_out base g sp fl V).sp = sp := rfl

private theorem assemble (h : Marked s₀ init key m t)
    (sp : u.sp = t.sp)
    (reg : ∀ r : Fin 31, 19 ≤ r.val → (r.val ≤ 20 ∨ 29 ≤ r.val) → u.g[r.val] = t.g[r.val])
    (c : LengthStore.Constants u.g)
    (dst : u.g[0] = t.sp + 8#64) (src : u.g[1] = t.g[29] - 72#64)
    (mem : ∀ q : BitVec 64, 8 ≤ (q - (addr init + 56#64)).toNat → u.V q = t.V q)
    (data : Buffer u.V (addr init) (Sha.buffer 64 (tailByte m))) :
    LastBlock s₀ init key m u := by
  have target : t.g[29] - 72#64 = addr init := pointer h.toStable
  refine ⟨⟨⟨sp.trans h.sp,(reg 29 (by decide) (by decide)).trans h.fp,
    (reg 19 (by decide) (by decide)).trans h.dst,?_,?_⟩,
    (reg 20 (by decide) (by decide)).trans h.keyPtr,c⟩,
    dst.trans (by rw [h.sp]),src.trans target,?_,?_⟩
  · apply h.saved.transfer
    intro j lo hi
    apply mem
    unfold addr
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro q out
    refine (mem q ?_).trans (h.frame q out)
    unfold Beyond at out
    unfold addr
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at out ⊢
    omega
  · rw [dst,h.sp]
    intro i
    refine (mem _ ?_).trans (h.state i)
    unfold addr
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · rw [src,target]
    exact data

theorem lastBlock (base : BitVec 64) (msg : Full.Message s₀ init m)
    (h : Marked s₀ init key m t) :
    LastBlock s₀ init key m (block16_out base t.g t.sp t.fl t.V) := by
  have args := LengthStore.args base t.g t.sp t.fl t.V
  refine assemble h (sp_eq base t.g t.sp t.fl t.V) (LengthStore.saved base t.g t.sp t.fl t.V)
    (LengthStore.constants base t.g t.sp t.fl t.V) args.1 args.2 ?_ ?_
  · intro q away
    rw [LengthStore.stores,h.last]
    exact LengthStore.putOther _ _ _ _ _ away
  · exact LengthStore.buffer base t.g t.sp t.fl t.V h.data msg.length
      (by rw [h.len,msg.count]) h.last

theorem innerResult (h : LastBlock s₀ init key m t)
    (post : Result s₀ init t (finalState (keyBlock key 0x36) m) u) :
    HasInner s₀ init key m u := by
  have r := post.regs
  have c := h.constants
  refine ⟨⟨post.toStable,(r 20 (by decide) (by decide)).trans h.keyPtr,?_⟩,post.state⟩
  exact ⟨(congrArg low (r 26 (by decide) (by decide))).trans c.word0,
    (congrArg low (r 21 (by decide) (by decide))).trans c.word2,
    (congrArg low (r 24 (by decide) (by decide))).trans c.word3,
    (congrArg low (r 27 (by decide) (by decide))).trans c.word4,
    (congrArg low (r 22 (by decide) (by decide))).trans c.word5,
    (congrArg low (r 28 (by decide) (by decide))).trans c.word6,
    (congrArg low (r 25 (by decide) (by decide))).trans c.word7⟩

theorem completeInner (im : Image E base) (eng : Engine E s₀ base init ptr keys)
    (msg : Full.Message s₀ init m) (space : Space E s₀ init)
    (rd : Readable s₀ init (addr init)) (site : CallAt E base 120) :
    Contract E (pcAt base 90) (pcAt base 121)
      (holds s₀ (Marked s₀ init key m)) (holds s₀ (HasInner s₀ init key m)) := by
  apply fromHolds
  intro v h
  have pre := lastBlock base msg h
  have wr (i : Nat) (hi : i < 8) : WriteOK E s₀ (v.g[23] + BitVec.ofNat 64 i) 1 := by
    rw [h.last,BitVec.add_assoc,← BitVec.ofNat_add]
    exact space.byte _ (by omega)
  refine Contract.seq (block16 E im.good im.det s₀ base v.g v.sp v.fl v.V im.code
    (LengthStore.access base v.g v.sp v.fl v.V wr)) ?_
  refine Contract.conseq (fun _ p => p)
    (compress im eng 120 (by decide) site pre.toStable pre.dstPtr
      (by rw [pre.srcPtr]; exact rd) pre.input pre.state) ?_
  rintro _ ⟨w,post,snap⟩
  exact ⟨w,innerResult pre post,snap⟩

theorem throughInner (im : Image E base) (eng : Engine E s₀ base init ptr keys)
    (h : Start E s₀ init key) (msg : Full.Message s₀ init m)
    (space : Space E s₀ init) (first : CallAt E base 45) (body : CallAt E base 52)
    (last : CallAt E base 120)
    (ipad : Compression.Normal s₀ (stack init + 72#64) 64)
    (tail : Compression.Normal s₀ (addr init) 64) :
    Contract E (pcAt base 0) (pcAt base 121)
      (atSnap s₀ init) (holds s₀ (HasInner s₀ init key m)) :=
  Contract.seq (Full.throughMessage im eng h msg first body ipad)
    (Contract.seq (Padding.contract im msg space)
      (completeInner im eng msg space (internalBlock 136 (by decide) tail h.slots.bound) last))

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
