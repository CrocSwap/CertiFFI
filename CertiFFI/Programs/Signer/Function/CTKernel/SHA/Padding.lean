/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Flow
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Zero
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.HmacCopy

/-! Preserve the chaining state and the saved frame during tail construction. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Padding
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def addr (init : StateSnap) := stack init + 136#64

def suffix (init : StateSnap) (m : ByteArray) :=
  init.g[2] + BitVec.ofNat 64 (64 * (m.size / 64))

def chain (key : Bytes 32) (m : ByteArray) :=
  consume m (Full.seed key) (m.size / 64) (Nat.le_refl _)

structure Space (E : Env) (s₀ : State) (init : StateSnap) : Prop where
  pair : ∀ i : Nat, i < 4 →
    WriteNormalOK E s₀ (addr init + BitVec.ofNat 64 (16 * i)) 16 ∧
    Mem.Store.isAligned (addr init + BitVec.ofNat 64 (16 * i)) 8 = true
  byte : ∀ i : Nat, i < 64 → WriteOK E s₀ (addr init + BitVec.ofNat 64 i) 1

structure Kept (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Full.Core s₀ init t where
  state : Buffer t.V (stack init + 8#64) (Sha.nativeState (chain key m))
  left : (low t.g[24]).toNat = m.size % 64

structure Ready (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Kept s₀ init key m t where
  target : t.g[8] = addr init
  src : t.g[9] = suffix init m
  count : (t.g[10].setWidth 32).toNat = m.size % 64
  last : t.g[23] = addr init + 56#64
  clear : ∀ i : Nat, i < 64 → t.V (addr init + BitVec.ofNat 64 i) = some 0#8

structure Moved (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Kept s₀ init key m t where
  target : t.g[8] = addr init + BitVec.ofNat 64 (m.size % 64)
  last : t.g[23] = addr init + 56#64
  copied : Buffer t.V (addr init) (rest m)
  clear : ∀ i : Nat, m.size % 64 ≤ i → i < 56 → t.V (addr init + BitVec.ofNat 64 i) = some 0#8

structure Marked (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Kept s₀ init key m t where
  last : t.g[23] = addr init + 56#64
  data : Filled m t.V (addr init)

variable {E : Env} {s₀ : State} {init t u : StateSnap} {m : ByteArray}

theorem access (msg : Full.Message s₀ init m) (a : Space E s₀ init) :
    Copy.Access E s₀ (suffix init m) (addr init) (m.size % 64) := by
  unfold suffix
  constructor
  · have := msg.bound
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact msg.normal _ (by omega)
  · intro i hi
    exact a.byte i (by omega)
  · intro i j _
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have sep := msg.sep (64 * (m.size / 64) + j.val) (by omega)
    intro eq
    rw [eq] at sep
    unfold Beyond addr at sep
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at sep
    omega

variable {key : Bytes 32}

theorem Kept.transfer (h : Kept s₀ init key m t) (sp : u.sp = t.sp)
    (saved : ∀ r : Fin 31, 19 ≤ r.val → r.val ≠ 23 → u.g[r.val] = t.g[r.val])
    (same : ∀ q, 64 ≤ (q - addr init).toNat → u.V q = t.V q) :
    Kept s₀ init key m u := by
  refine ⟨⟨⟨sp.trans h.sp,(saved 29 (by decide) (by decide)).trans h.fp,
      (saved 19 (by decide) (by decide)).trans h.dst,?_,?_⟩,
      (saved 20 (by decide) (by decide)).trans h.keyPtr,
      (congrArg low (saved 21 (by decide) (by decide))).trans h.len,
      (saved 22 (by decide) (by decide)).trans h.msg⟩, ?_, ?_⟩
  · apply h.saved.transfer
    intro j lo hi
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
  · exact (congrArg (fun x => (low x).toNat) (saved 24 (by decide) (by decide))).trans h.left

theorem pointer (h : Stable s₀ init t) : Zero.p t.g = addr init := by
  unfold Zero.p addr
  rw [h.fp]
  bv_omega

theorem setup (base : BitVec 64) (h : Full.Done s₀ init key m t) :
    let w := block9_out base t.g t.sp t.fl t.V
    Ready s₀ init key m (block10_out base w.g w.sp w.fl w.V) := by
  let w := block9_out base t.g t.sp t.fl t.V
  let v := block10_out base w.g w.sp w.fl w.V
  have target := pointer h.toStable
  have k : Kept s₀ init key m t := ⟨h.toCore,h.state,h.left⟩
  have mid : Kept s₀ init key m w := by
    refine k.transfer rfl (fun r lo ne => (Zero.saved base t.g t.sp t.fl t.V r lo ne).1) ?_
    rw [← target]
    exact Zero.frame base t.g t.sp t.fl t.V
  have keepV : Kept s₀ init key m v :=
    mid.transfer rfl (fun r lo ne => (Zero.saved base w.g w.sp w.fl w.V r lo ne).2)
      (fun _ _ => rfl)
  obtain ⟨dst,src,count⟩ := Zero.setup base w.g w.sp w.fl w.V
  refine ⟨keepV,dst.trans (pointer mid.toStable),?_,?_,?_,?_⟩
  · rw [src,mid.msg,show w.g[8] = t.g[8] from Zero.offset ..,h.offset]
    rfl
  · rw [← Full.lowWidth,count,mid.left]
  · exact (Zero.endPtr base w.g w.sp w.fl w.V).trans
      ((Zero.pointers base t.g t.sp t.fl t.V).2.trans (congrArg (· + 56#64) target))
  · rw [← target]
    exact Zero.cleared base t.g t.sp t.fl t.V

abbrev regs : Copy.Registers := ⟨9,8,10,11⟩

theorem moved (h : Ready s₀ init key m t)
    (copy : Copy.Loop regs t (rest m) (m.size % 64) u) :
    Moved s₀ init key m u := by
  have saved (r : Fin 31) (lo : 19 ≤ r.val) : u.g[r.val] = t.g[r.val] := by
    apply copy.saved <;> simp <;> omega
  have mem (q : BitVec 64) (out : m.size % 64 ≤ (q - addr init).toNat) : u.V q = t.V q := by
    apply copy.memory
    intro i
    change q ≠ t.g[8] + BitVec.ofNat 64 i.val
    rw [h.target]
    intro e
    rw [e] at out
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at out
    omega
  refine ⟨h.toKept.transfer copy.stack (fun r lo _ => saved r lo) (fun q hi => mem q (by omega)),
    ?_,(saved 23 (by decide)).trans h.last,?_,?_⟩
  · rw [← h.target]
    exact copy.cursor.target
  · rw [← h.target]
    exact copy.finish
  · intro i lo hi
    refine (mem _ ?_).trans (h.clear i (by omega))
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega

theorem marked (base : BitVec 64) (len : Length m.size) (h : Moved s₀ init key m t) :
    Marked s₀ init key m (block12_out base t.g t.sp t.fl t.V) := by
  have reg := Zero.markSaved base t.g t.sp t.fl t.V
  have mem := Zero.marker base t.g t.sp t.fl t.V
  rw [h.target] at mem
  refine ⟨h.toKept.transfer rfl (fun r lo _ => reg r lo) ?_,
    (reg 23 (by decide)).trans h.last, ?_⟩
  · intro q hi
    rw [mem]
    apply Copy.put_other
    intro eq
    rw [eq] at hi
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at hi
    omega
  · rw [mem]
    exact mark len h.copied h.clear

variable {base : BitVec 64}

theorem copyLoop (im : Image E base) (msg : Full.Message s₀ init m) (space : Space E s₀ init) :
    Contract E (pcAt base 71) (pcAt base 75)
      (holds s₀ (Ready s₀ init key m)) (holds s₀ (Moved s₀ init key m)) := by
  apply fromHolds
  intro v h
  have req := access msg space
  rw [← h.src, ← h.target] at req
  have data : Buffer v.V v.g[9] (rest m) := by
    rw [h.src]
    exact rest_read (Full.source msg h.toStable)
  have start : Copy.Loop regs v (rest m) 0 v := Copy.Loop.start data h.count
  have edges := Copy.CtHmacSha256.edges11 E s₀ base im.good im.det im.code (im.low 71 (by decide))
    v (rest m) (bounds msg.length).1 req
  have loop := Gen.CtHmacSha256Region.loop2_dowhile E base (m.size % 64 - 1)
    (fun k => holds s₀ (Copy.Loop regs v (rest m) (m.size % 64 - 1 - k)))
    (holds s₀ (Copy.Loop regs v (rest m) (m.size % 64))) edges.back edges.exit
  rw [Nat.sub_self] at loop
  refine Contract.conseq (fun _ p => ⟨v,start,p⟩) loop ?_
  rintro _ ⟨w,post,snap⟩
  exact ⟨w,moved h post,snap⟩

theorem contract (im : Image E base) (msg : Full.Message s₀ init m) (space : Space E s₀ init) :
    Contract E (pcAt base 61) (pcAt base 90)
      (holds s₀ (Full.Done s₀ init key m)) (holds s₀ (Marked s₀ init key m)) := by
  have len := bounds msg.length
  refine Contract.seq ?_ (Contract.seq (copyLoop (key := key) im msg space) ?_)
  · apply fromHolds
    intro v h
    have a := space.pair
    rw [← pointer h.toStable] at a
    refine Contract.seq (block9_fall E im.good im.det s₀ base v.g v.sp v.fl v.V im.code
      (Zero.access base v.g v.sp v.fl v.V a) (im.target 87 (by decide) (by decide +kernel))
      (Zero.notEmpty base v.g v.sp v.fl v.V (by rw [h.left]; exact len.1))) ?_
    let w := block9_out base v.g v.sp v.fl v.V
    exact establish (block10 E im.good im.det s₀ base w.g w.sp w.fl w.V im.code {}) (setup base h)
  · apply fromHolds
    intro v h
    have wr : WriteOK E s₀ v.g[8] 1 := by
      rw [h.target]
      exact space.byte _ (by omega)
    exact establish (block12_taken E im.good im.det s₀ base v.g v.sp v.fl v.V im.code
      (Zero.markAccess base v.g v.sp v.fl v.V wr)
      (im.target 90 (by decide) (by decide +kernel))
      (Zero.short base v.g v.sp v.fl v.V (by rw [h.left]; omega))) (marked base msg.length h)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Padding
end
