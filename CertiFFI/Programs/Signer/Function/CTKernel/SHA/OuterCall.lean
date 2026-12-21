/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.OuterIV
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.OuterMask

/-! Compress the outer key block without disturbing the saved inner digest. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure WithDigest (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Stable s₀ init t where
  data : Buffer t.V (stack init + 40#64) (digest (keyBlock key 0x36) m)

structure OuterReady (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends WithDigest s₀ init key m t where
  dstPtr : t.g[0] = stack init + 8#64
  srcPtr : t.g[1] = stack init + 72#64
  state : Buffer t.V t.g[0] (Sha.nativeState Sha.initial)
  pad : Buffer t.V t.g[1] (keyBlock key 0x5c)

structure Outer (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends WithDigest s₀ init key m t where
  state : Buffer t.V (stack init + 8#64)
    (Sha.nativeState (Sha.compress Sha.initial (keyBlock key 0x5c)))

variable {E : Env} {s₀ : State} {init t u : StateSnap} {base ptr : BitVec 64} {keys : View}
  {key : Bytes 32} {m : ByteArray}

theorem outerReady (base : BitVec 64) (h : Masked s₀ init key m t) :
    OuterReady s₀ init key m (block19_out base t.g t.sp t.fl t.V) := by
  have r := OuterIV.untouched base t.g t.sp t.fl t.V
  have mem := OuterIV.frame base t.g t.sp t.fl t.V h.constants
  rw [h.sp] at mem
  obtain ⟨a,b⟩ := OuterIV.args base t.g t.sp t.fl t.V
  refine ⟨⟨⟨(OuterIV.sp_eq base t.g t.sp t.fl t.V).trans h.sp,
    (r 29 (by decide)).trans h.fp,(r 19 (by decide)).trans h.dst,?_,?_⟩,?_⟩,
    a.trans (by rw [h.sp]),b.trans (by rw [h.sp]),?_,?_⟩
  · apply h.saved.transfer
    intro i lo hi
    rw [h.sp]
    apply mem <;> simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] <;> omega
  · intro q out
    rw [h.sp]
    refine (mem q ?_ ?_).trans (h.frame q out)
    all_goals
      unfold Beyond at out
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at out ⊢
      omega
  · intro i
    rw [h.sp]
    refine (mem _ ?_ ?_).trans (h.data i)
    all_goals simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]; omega
  · rw [a]
    exact OuterIV.initial base t.g t.sp t.fl t.V h.constants
  · rw [b]
    have p := h.progress
    rw [← h.sp] at p
    exact OuterIV.pad base t.g t.sp t.fl t.V h.constants p

theorem outerCall (im : Image E base) (eng : Engine E s₀ base init ptr keys)
    (h : Start E s₀ init key) (site : CallAt E base 157)
    (normal : Compression.Normal s₀ (stack init + 72#64) 64) :
    Contract E (pcAt base 145) (pcAt base 158)
      (holds s₀ (Masked s₀ init key m)) (holds s₀ (Outer s₀ init key m)) := by
  apply fromHolds
  intro v mask
  have pre := outerReady base mask
  have rd : Readable s₀ init (stack init + 72#64) :=
    internalBlock 72 (by decide) normal h.slots.bound
  refine Contract.seq (block19 E im.good im.det s₀ base v.g v.sp v.fl v.V im.code
    (OuterIV.access _ _ _ _ _ (by rw [mask.sp]; exact h.slots.stack)
      (by rw [mask.sp]; exact h.write) ?_)) ?_
  · rw [mask.sp]
    intro i hi
    refine ⟨⟨eng.write i hi,?_⟩,eng.align i hi⟩
    intro j hj
    rw [BitVec.add_assoc (stack init + 8#64),← BitVec.ofNat_add]
    exact eng.normal _ (by omega)
  · refine Contract.conseq (fun _ p => p)
      (compress im eng 157 (by decide) site pre.toStable pre.dstPtr
        (by rw [pre.srcPtr]; exact rd) pre.pad pre.state) ?_
    rintro _ ⟨w,post,snap⟩
    refine ⟨w,⟨⟨post.toStable,?_⟩,post.state⟩,snap⟩
    intro i
    refine (post.same _ ?_ ?_).trans (pre.data i)
    all_goals simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]; omega

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
