/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Return
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Prepared

/-! A compression call from HMAC uses 304 bytes below the HMAC frame.
The saved pairs and all bytes beyond the two frames survive the call. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def Beyond (init : StateSnap) (q : BitVec 64) :=
  608 ≤ (q - (stack init - 304#64)).toNat

structure Stable (s₀ : State) (init t : StateSnap) : Prop where
  sp : t.sp = stack init
  fp : t.g[29] = stack init + 208#64
  dst : t.g[19] = init.g[0]
  saved : Front.Saved s₀ t.V (stack init) init.g
  frame : ∀ q, Beyond init q → t.V q = init.V q

structure Engine (E : Env) (s₀ : State) (base : BitVec 64) (init : StateSnap)
    (ptr : BitVec 64) (keys : View) : Prop where
  image : Compression.Image E base
  slots : Expansion.Slots E s₀ (stack init - 304#64)
  saves : Frame.Slots E s₀ (stack init - 304#64)
  normal : Compression.Normal s₀ (stack init + 8#64) 32
  low : (stack init + 8#64).toNat + 32 ≤ 2 ^ 55
  align : ∀ i, i < 4 → Mem.Store.isAligned
    (stack init + 8#64 + BitVec.ofNat 64 (8 * i)) 4 = true
  write : ∀ i, i < 4 → WriteOK E s₀ (stack init + 8#64 + BitVec.ofNat 64 (8 * i)) 8
  table : Table keys
  keyRead : ∀ i, i < 64 → ReadOK s₀ init.V (ptr + BitVec.ofNat 64 (4 * i)) 4 (keys i)
  keySep : ∀ i, i < 256 → Beyond init (ptr + BitVec.ofNat 64 i)
  relocated : ∀ (s : Sha256State) (t : StateSnap),
    (Setup.out base t.g t.sp t.fl t.V s).g[16] = ptr

structure Readable (s₀ : State) (init : StateSnap) (src : BitVec 64) : Prop where
  normal : Compression.Normal s₀ src 64
  low : src.toNat + 64 ≤ 2 ^ 55
  sep : ∀ i, i < 64 → 304 ≤ (src + BitVec.ofNat 64 i - (stack init - 304#64)).toNat

structure Result (s₀ : State) (init t : StateSnap) (s : Sha256State) (u : StateSnap)
    : Prop extends Stable s₀ init u where
  state : Buffer u.V (stack init + 8#64) (Sha.nativeState s)
  regs : ∀ i : Fin 31, 19 ≤ i.val → i.val < 30 → u.g[i.val] = t.g[i.val]
  same : ∀ q, 304 ≤ (q - (stack init - 304#64)).toNat →
    32 ≤ (q - (stack init + 8#64)).toNat → u.V q = t.V q

section
variable {E : Env} {s₀ : State} {base ptr pc : BitVec 64} {keys : View} {init t u : StateSnap}
  {s : Sha256State} {b : Bytes 64}

theorem Live.stable (h : Live s₀ init t) : Stable s₀ init t := by
  refine ⟨h.sp, h.fp, h.dst, h.saved, ?_⟩
  intro q out
  apply h.outside
  change 608 ≤ (q - (stack init - 304#64)).toNat at out
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at out ⊢
  omega

def sub (s₀ : State) (t : StateSnap) (pc : BitVec 64) (s : Sha256State)
    (b : Bytes 64) (ptr : BitVec 64) (keys : View) : Compression.Call :=
  ⟨linked pc t, s₀, s, b, ptr, keys⟩

theorem requirements (pc : BitVec 64) (eng : Engine E s₀ base init ptr keys)
    (h : Stable s₀ init t) (dst : t.g[0] = stack init + 8#64)
    (rd : Readable s₀ init t.g[1]) (input : Buffer t.V t.g[1] b)
    (state : Buffer t.V t.g[0] (Sha.nativeState s)) :
    Compression.Requirements E base (sub s₀ t pc s b ptr keys) := by
  have ds : (sub s₀ t pc s b ptr keys).dst = t.g[0] := by
    simp [Compression.Call.dst, sub, linked]
  have ss : (sub s₀ t pc s b ptr keys).src = t.g[1] := by
    simp [Compression.Call.src, sub, linked]
  have sp : (sub s₀ t pc s b ptr keys).stack = stack init - 304#64 := by
    simp [Compression.Call.stack, sub, linked, h.sp]
  constructor
  · rw [sp]; exact eng.slots
  · rw [sp]; exact eng.saves
  · rw [ss]; exact input
  · rw [ds]; exact state
  · rw [ss]; exact rd.normal
  · rw [ds,dst]; exact eng.normal
  · rw [ss]; exact rd.low
  · rw [ds,dst]; exact eng.low
  · rw [ds,dst]; exact eng.align
  · rw [ds,dst]; exact eng.write
  · intro i hi
    unfold Compression.Outside
    rw [ss,sp]
    exact rd.sep i hi
  · intro i hi
    unfold Compression.Outside
    rw [ds,dst,sp]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro i hi
    unfold Compression.Outside
    rw [sp]
    exact Nat.le_trans (by decide : 304 ≤ 608) (eng.keySep i hi)
  · exact eng.table
  · intro i hi
    have r := eng.keyRead i hi
    refine ⟨?_,r.normal,r.low⟩
    intro j hj
    refine Eq.trans ?_ (r.bytes j hj)
    apply h.frame
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact eng.keySep _ (by omega)
  · exact eng.relocated s

theorem result (h : Stable s₀ init t) (dst : t.g[0] = stack init + 8#64)
    (post : Compression.Post (sub s₀ t pc s b ptr keys) u) :
    Result s₀ init t (Sha.compress s b) u := by
  have ds : (sub s₀ t pc s b ptr keys).dst = stack init + 8#64 := by
    simp [Compression.Call.dst, sub, linked, dst]
  have sp : (sub s₀ t pc s b ptr keys).stack = stack init - 304#64 := by
    simp [Compression.Call.stack, sub, linked, h.sp]
  have regs (i : Fin 31) (lo : 19 ≤ i.val) (hi : i.val < 30) : u.g[i.val] = t.g[i.val] := by
    rw [post.regs i lo]
    simp (disch := omega) [sub, linked]
  have same (q : BitVec 64) (out : 304 ≤ (q - (stack init - 304#64)).toNat)
      (off : 32 ≤ (q - (stack init + 8#64)).toNat) : u.V q = t.V q := by
    apply post.outside
    · unfold Compression.Outside
      rw [sp]
      exact out
    · rw [ds]
      exact off
  refine ⟨⟨post.sp.trans h.sp, (regs 29 (by decide) (by decide)).trans h.fp,
    (regs 19 (by decide) (by decide)).trans h.dst, ?_, ?_⟩, ?_, regs, same⟩
  · apply h.saved.transfer
    intro j lo hi
    apply same <;> simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega
  · intro q out
    refine (same q (Nat.le_trans (by decide : 304 ≤ 608) out) ?_).trans (h.frame q out)
    unfold Beyond at out
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at out ⊢
    omega
  · rw [← ds]
    exact post.state

def CallAt (E : Env) (base : BitVec 64) (i : Nat) : Prop :=
  ∃ imm, Link E (pcAt base i) (Gen.CtSha256CompressBlocks.pcAt base 0) imm

theorem compress (im : Image E base) (eng : Engine E s₀ base init ptr keys)
    (i : Nat) (hi : i+1 < Gen.CtHmacSha256.count) (site : CallAt E base i)
    (h : Stable s₀ init t) (dst : t.g[0] = stack init + 8#64)
    (rd : Readable s₀ init t.g[1]) (input : Buffer t.V t.g[1] b)
    (state : Buffer t.V t.g[0] (Sha.nativeState s)) :
    Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s₀ t)
      (holds s₀ (Result s₀ init t (Sha.compress s b))) := by
  obtain ⟨imm,link⟩ := site
  obtain ⟨w,resume⟩ := im.code.2 _ hi
  have low := im.low _ hi
  have next : pcAt base (i+1) = pcAt base i + 4#64 := by
    unfold pcAt
    rw [Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [next] at resume low ⊢
  have hr := requirements (pcAt base i) eng h dst rd input state
  refine Contract.conseq (fun _ p => p)
    (Compression.invoke eng.image hr link resume low (t := t) rfl) ?_
  rintro _ ⟨u,post,snap⟩
  exact ⟨u,result h dst post,snap⟩

end

variable {E : Env} {s₀ : State} {base ptr : BitVec 64} {keys : View} {init : StateSnap}

theorem internalBlock (off : Nat) (hi : off + 64 ≤ 304)
    (normal : Compression.Normal s₀ (stack init + BitVec.ofNat 64 off) 64)
    (bound : (stack init).toNat + 304 ≤ 2 ^ 55) :
    Readable s₀ init (stack init + BitVec.ofNat 64 off) := by
  refine ⟨normal, ?_, ?_⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro i h
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

structure Inner (s₀ : State) (init : StateSnap) (key : Bytes 32) (u : StateSnap)
    : Prop extends Stable s₀ init u where
  keyPtr : u.g[20] = init.g[1]
  len : low u.g[21] = low init.g[3]
  msg : u.g[22] = init.g[2]
  state : Buffer u.V (stack init + 8#64)
    (Sha.nativeState (Sha.compress Sha.initial (keyBlock key 0x36)))

theorem firstCall {key : Bytes 32} (im : Image E base) (eng : Engine E s₀ base init ptr keys)
    (h : Start E s₀ init key) (site : CallAt E base 45)
    (normal : Compression.Normal s₀ (stack init + 72#64) 64) :
    Contract E (pcAt base 0) (pcAt base 46)
      (atSnap s₀ init) (holds s₀ (Inner s₀ init key)) := by
  refine Contract.seq (prepared im h) ?_
  apply fromHolds
  intro v pre
  have rd : Readable s₀ init v.g[1] := by
    rw [pre.blockPtr]
    exact internalBlock 72 (by decide) normal h.slots.bound
  refine Contract.conseq (fun _ p => p)
    (compress im eng 45 (by decide) site pre.toLive.stable pre.statePtr rd pre.pad pre.initial) ?_
  rintro _ ⟨w,post,snap⟩
  have reg := post.regs
  exact ⟨w, ⟨post.toStable, (reg 20 (by decide) (by decide)).trans pre.keyPtr,
    (congrArg low (reg 21 (by decide) (by decide))).trans pre.len,
    (reg 22 (by decide) (by decide)).trans pre.msg, post.state⟩, snap⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
