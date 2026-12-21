/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.ThroughInner
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Serialize

/-! Set aside the inner digest and run the second key mask loop. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

structure Encoded (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Stable s₀ init t where
  constants : LengthStore.Constants t.g
  data : Buffer t.V (stack init + 40#64) (digest (keyBlock key 0x36) m)

structure BeforeMask (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Encoded s₀ init key m t where
  src : Mask.source true t.g = init.g[1]
  dstPad : t.g[8] = stack init + 72#64
  count : t.g[9] = 32#64
  byteMask : t.g[10] = 92#64

structure Masked (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Encoded s₀ init key m t where
  progress : Copy.Progress t.V init.g[1] (stack init + 72#64) key 0x5c 32

variable {E : Env} {s₀ : State} {init t u : StateSnap} {base ptr : BitVec 64} {keys : View}

theorem LengthStore.Constants.keep (h : LengthStore.Constants t.g)
    (reg : ∀ i : Fin 31, 21 ≤ i.val → u.g[i.val] = t.g[i.val]) :
    LengthStore.Constants u.g :=
  ⟨(congrArg low (reg 26 (by decide))).trans h.word0,
    (congrArg low (reg 21 (by decide))).trans h.word2,
    (congrArg low (reg 24 (by decide))).trans h.word3,
    (congrArg low (reg 27 (by decide))).trans h.word4,
    (congrArg low (reg 22 (by decide))).trans h.word5,
    (congrArg low (reg 28 (by decide))).trans h.word6,
    (congrArg low (reg 25 (by decide))).trans h.word7⟩

theorem Stable.step (h : Stable s₀ init t) (sp : u.sp = t.sp)
    (fp : u.g[29] = t.g[29]) (dst : u.g[19] = t.g[19])
    (same : ∀ q, 32 ≤ (q - (stack init + 40#64)).toNat →
      32 ≤ (q - (stack init + 72#64)).toNat → u.V q = t.V q) :
    Stable s₀ init u := by
  refine ⟨sp.trans h.sp,fp.trans h.fp,dst.trans h.dst,?_,?_⟩
  · apply h.saved.transfer
    intro i lo hi
    apply same <;> simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] <;> omega
  · intro q out
    refine (same q ?_ ?_).trans (h.frame q out)
    all_goals
      unfold Beyond at out
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at out ⊢
      omega

variable {key : Bytes 32} {m : ByteArray}

theorem serialize (im : Image E base) (eng : Engine E s₀ base init ptr keys)
    (slots : Front.Slots E s₀ (stack init)) (space : Serialize.Space E s₀ (stack init)) :
    Contract E (pcAt base 121) (pcAt base 140)
      (holds s₀ (HasInner s₀ init key m)) (holds s₀ (BeforeMask s₀ init key m)) := by
  apply fromHolds
  intro v h
  let s := finalState (keyBlock key 0x36) m
  let x := stateView s
  have ok := Serialize.access base v.g v.sp v.fl v.V (E := E) (s₀ := s₀) (s := s)
    (by rw [h.sp]; exact slots.stack) (by rw [h.sp]; exact space)
    (by rw [h.sp]; exact h.digest) (by rw [h.sp]; exact eng.normal) (by rw [h.sp]; exact eng.low)
  refine establish (block17 E im.good im.det s₀ base v.g v.sp v.fl v.V
    (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) im.code ok) ?_
  have r := Serialize.saved base v.g v.sp v.fl v.V x
  obtain ⟨sp,a,b,c⟩ := Serialize.args base v.g v.sp v.fl v.V x
  refine ⟨⟨h.toStable.step sp (r 29 (by decide)) (r 19 (by decide)) ?_,
    h.constants.keep (fun i hi => r i (by omega)),?_⟩,
    (r 20 (by decide)).trans h.keyPtr,a.trans (by rw [h.sp]),b,c⟩
  · intro q away _
    rw [← h.sp] at away
    exact Serialize.frame base v.g v.sp v.fl v.V x q away
  · rw [← h.sp]
    exact Serialize.stored base v.g v.sp v.fl v.V s

theorem masked (h : BeforeMask s₀ init key m t) (post : Mask.Progress true t key 32 u) :
    Masked s₀ init key m u := by
  have same (q : BitVec 64) (away : 32 ≤ (q - (stack init + 72#64)).toNat) :
      u.V q = t.V q := by
    apply post.memory
    intro i eq
    rw [eq,h.dstPad] at away
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at away
    omega
  refine ⟨⟨h.toStable.step post.stack (post.saved 29 (by decide) (by decide))
    (post.saved 19 (by decide) (by decide)) (fun q _ => same q),
    h.constants.keep (fun i hi => post.saved i (by omega) (by omega)),?_⟩,?_⟩
  · intro i
    refine (same _ ?_).trans (h.data i)
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · rw [← h.src,← h.dstPad]
    exact post.cursor.progress

theorem outerMask (im : Image E base) (start : Start E s₀ init key)
    (sep : ∀ i : Fin 32, Beyond init (init.g[1] + BitVec.ofNat 64 i.val)) :
    Contract E (pcAt base 140) (pcAt base 145)
      (holds s₀ (BeforeMask s₀ init key m)) (holds s₀ (Masked s₀ init key m)) := by
  apply fromHolds
  intro v h
  have a := start.copy
  rw [← h.src,← h.dstPad] at a
  have begun : Mask.Progress true v key 0 v := by
    apply Mask.start
    · rw [h.src]
      intro i
      exact (h.frame _ (sep i)).trans (start.input i)
    · rw [h.byteMask]
      rfl
    · rw [h.count]
      rfl
  refine Contract.conseq (fun _ p => ⟨v,begun,p⟩) (Mask.outerLoop im a key) ?_
  rintro _ ⟨w,post,snap⟩
  exact ⟨w,masked h post,snap⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
