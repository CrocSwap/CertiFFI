/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.OuterCall

/-! Zero the outer message block and copy the inner digest into it. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.OuterCopy
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks Padding
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000

abbrev regs : Copy.Registers := ⟨10,9,11,12⟩

structure Kept (s₀ : State) (init : StateSnap) (key : Bytes 32)
    (t : StateSnap) : Prop extends Stable s₀ init t where
  state : Buffer t.V (stack init + 8#64)
    (Sha.nativeState (Sha.compress Sha.initial (keyBlock key 0x5c)))

structure Ready (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Kept s₀ init key t where
  src : t.g[10] = stack init + 40#64
  data : Buffer t.V t.g[10] (digest (keyBlock key 0x36) m)
  target : t.g[9] = addr init
  count : t.g[11] = 32#64
  last : t.g[8] = addr init + 56#64
  clear : ∀ i : Nat, i < 64 → t.V (addr init + BitVec.ofNat 64 i) = some 0#8

structure Moved (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Kept s₀ init key t where
  target : t.g[9] = addr init + 32#64
  last : t.g[8] = addr init + 56#64
  copied : Buffer t.V (addr init) (digest (keyBlock key 0x36) m)
  clear : ∀ i : Nat, 32 ≤ i → i < 56 → t.V (addr init + BitVec.ofNat 64 i) = some 0#8

variable {E : Env} {s₀ : State} {base : BitVec 64} {init t u : StateSnap}
  {key : Bytes 32} {m : ByteArray}

theorem Kept.transfer (h : Kept s₀ init key t) (sp : u.sp = t.sp)
    (saved : ∀ r : Fin 31, 19 ≤ r.val → u.g[r.val] = t.g[r.val])
    (same : ∀ q, 64 ≤ (q - addr init).toNat → u.V q = t.V q) :
    Kept s₀ init key u := by
  refine ⟨⟨sp.trans h.sp,(saved 29 (by decide)).trans h.fp,
    (saved 19 (by decide)).trans h.dst,?_,?_⟩,?_⟩
  · apply h.saved.transfer
    intro i lo hi
    apply same
    unfold addr
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro q out
    refine (same q ?_).trans (h.frame q out)
    unfold Beyond at out
    unfold addr
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at out ⊢
    omega
  · intro i
    refine (same _ ?_).trans (h.state i)
    unfold addr
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega

theorem ready (base : BitVec 64) (h : Outer s₀ init key m t) :
    Ready s₀ init key m (block20_out base t.g t.sp t.fl t.V) := by
  have core : Kept s₀ init key t := ⟨h.toStable,h.state⟩
  have p := pointer h.toStable
  have same (q : BitVec 64) (far : 64 ≤ (q - addr init).toNat) :
      (block20_out base t.g t.sp t.fl t.V).V q = t.V q := by
    rw [Zero.outerSame]
    apply Zero.frame
    rw [p]
    exact far
  obtain ⟨a,b,c,d⟩ := Zero.outerArgs base t.g t.sp t.fl t.V
  rw [p] at a b
  refine ⟨core.transfer (Zero.outerSp base t.g t.sp t.fl t.V) (Zero.outerSaved base t.g t.sp t.fl t.V) same,
    c.trans (by rw [h.sp]),?_,a,d,b,?_⟩
  · rw [c.trans (show t.sp + 40#64 = stack init + 40#64 by rw [h.sp])]
    intro i
    refine (same _ ?_).trans (h.data i)
    unfold addr
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [Zero.outerSame,← p]
    exact Zero.cleared base t.g t.sp t.fl t.V i hi

theorem moved (h : Ready s₀ init key m t)
    (copy : Copy.Loop regs t (digest (keyBlock key 0x36) m) (32) u) :
    Moved s₀ init key m u := by
  have saved (r : Fin 31) (lo : 19 ≤ r.val) : u.g[r.val] = t.g[r.val] := by
    apply copy.saved <;> simp <;> omega
  have mem (q : BitVec 64) (out : 32 ≤ (q - addr init).toNat) : u.V q = t.V q := by
    apply copy.memory
    intro i
    change q ≠ t.g[9] + BitVec.ofNat 64 i.val
    rw [h.target]
    intro e
    rw [e] at out
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at out
    omega
  refine ⟨h.toKept.transfer copy.stack saved (fun q hi => mem q (by omega)),
    ?_,(copy.saved 8 (by decide) (by decide) (by decide) (by decide)).trans h.last,?_,?_⟩
  · rw [← h.target]
    exact copy.cursor.target
  · rw [← h.target]
    exact copy.finish
  · intro i lo hi
    refine (mem _ ?_).trans (h.clear i (by omega))
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega

theorem contract (im : Image E base) (space : Space E s₀ init)
    (a : Copy.Access E s₀ (stack init + 40#64) (addr init) 32) :
    Contract E (pcAt base 158) (pcAt base 170)
      (holds s₀ (Outer s₀ init key m)) (holds s₀ (Moved s₀ init key m)) := by
  refine Contract.seq (pc₁ := pcAt base 166) ?_ (M := holds s₀ (Ready s₀ init key m)) ?_
  · apply fromHolds
    intro v h
    have wr := space.pair
    rw [← pointer h.toStable] at wr
    exact establish (block20 E im.good im.det s₀ base v.g v.sp v.fl v.V im.code
      (Zero.outerAccess base v.g v.sp v.fl v.V wr)) (ready base h)
  · apply fromHolds
    intro v h
    rw [← h.src,← h.target] at a
    let b := digest (keyBlock key 0x36) m
    have start : Copy.Loop regs v b 0 v := Copy.Loop.start h.data (by
      change (v.g[11].setWidth 32).toNat = 32
      rw [h.count]
      rfl)
    have edges := Copy.CtHmacSha256.edges21 E s₀ base im.good im.det im.code
      (im.low 166 (by decide)) v b (by decide) a
    have loop := Gen.CtHmacSha256Region.loop4_dowhile E base 31
      (fun k => holds s₀ (Copy.Loop regs v b (31 - k)))
      (holds s₀ (Copy.Loop regs v b 32)) edges.back edges.exit
    refine Contract.conseq (fun _ p => ⟨v,start,p⟩) loop ?_
    rintro _ ⟨w,post,snap⟩
    exact ⟨w,moved h post,snap⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.OuterCopy
end
