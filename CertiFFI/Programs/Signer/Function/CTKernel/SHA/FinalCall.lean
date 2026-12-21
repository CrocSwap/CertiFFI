/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.OuterCopy
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.OuterTail

/-! The final HMAC compression and the native result before serialization. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks Padding
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def outputState (key : Bytes 32) (m : ByteArray) :=
  finalState (keyBlock key 0x5c) (digest (keyBlock key 0x36) m).val

theorem final32 (p : Bytes 64) (b : Bytes 32) :
    finalState p b.val =
      Sha.compress (Sha.compress Sha.initial p) (Sha.buffer 64 (tailByte b.val)) := by
  have h (n : Nat) (hi : n ≤ b.val.size / 64) :
      consume b.val (Sha.compress Sha.initial p) n hi = Sha.compress Sha.initial p := by
    have := b.property
    have eq : n = 0 := by omega
    subst n
    rfl
  unfold finalState
  rw [h]

structure FinalInput (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends OuterCopy.Kept s₀ init key t where
  dstPtr : t.g[0] = stack init + 8#64
  srcPtr : t.g[1] = addr init
  data : Buffer t.V t.g[1] (Sha.buffer 64 (tailByte (digest (keyBlock key 0x36) m).val))

structure FinalOutput (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Stable s₀ init t where
  result : Buffer t.V (stack init + 8#64) (Sha.nativeState (outputState key m))

variable {E : Env} {s₀ : State} {init t : StateSnap} {base ptr : BitVec 64} {keys : View}
  {key : Bytes 32} {m : ByteArray}

theorem finishTail (base : BitVec 64) (h : OuterCopy.Moved s₀ init key m t) :
    FinalInput s₀ init key m (block22_out base t.g t.sp t.fl t.V) := by
  have args := OuterTail.args base t.g t.sp t.fl t.V
  have src := args.2.trans (pointer h.toStable)
  refine ⟨h.toKept.transfer (OuterTail.sp_eq base t.g t.sp t.fl t.V)
    (OuterTail.saved base t.g t.sp t.fl t.V)
    (OuterTail.frame base t.g t.sp t.fl t.V h.target h.last),
    args.1.trans (by rw [h.sp]),src,?_⟩
  rw [src]
  exact OuterTail.buffer base t.g t.sp t.fl t.V h.copied h.clear h.target h.last

theorem finalCall (im : Image E base) (eng : Engine E s₀ base init ptr keys)
    (space : Space E s₀ init) (rd : Readable s₀ init (addr init))
    (site : CallAt E base 183) :
    Contract E (pcAt base 170) (pcAt base 184)
      (holds s₀ (OuterCopy.Moved s₀ init key m)) (holds s₀ (FinalOutput s₀ init key m)) := by
  apply fromHolds
  intro v h
  have pre := finishTail base h
  have wr (i : Nat) (hi : i < 8) : WriteOK E s₀ (v.g[8] + BitVec.ofNat 64 i) 1 := by
    rw [h.last,BitVec.add_assoc,← BitVec.ofNat_add]
    exact space.byte _ (by omega)
  refine Contract.seq (block22 E im.good im.det s₀ base v.g v.sp v.fl v.V im.code
    (OuterTail.access base v.g v.sp v.fl v.V (by rw [h.target]; exact space.byte 32 (by decide)) wr)) ?_
  have state := pre.state
  rw [← pre.dstPtr] at state
  refine Contract.conseq (fun _ p => p)
    (compress im eng 183 (by decide) site pre.toStable pre.dstPtr
      (by rw [pre.srcPtr]; exact rd) pre.data state) ?_
  rintro _ ⟨w,post,snap⟩
  refine ⟨w,⟨post.toStable,?_⟩,snap⟩
  rw [outputState,final32]
  exact post.state

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
