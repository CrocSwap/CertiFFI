/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Subcall
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Full

/-! The HMAC full-block loop, including the nested compression frame. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Full
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def seed (key : Bytes 32) := Sha.compress Sha.initial (keyBlock key 0x36)

structure Message (s₀ : State) (init : StateSnap) (m : ByteArray) : Prop where
  length : Length m.size
  count : (low init.g[3]).toNat = m.size
  input : Buffer init.V init.g[2] (⟨m,rfl⟩ : Bytes m.size)
  sep : ∀ i, i < m.size → Beyond init (init.g[2] + BitVec.ofNat 64 i)
  normal : Compression.Normal s₀ init.g[2] m.size
  bound : init.g[2].toNat + m.size ≤ 2 ^ 55

structure Core (s₀ : State) (init t : StateSnap) : Prop extends Stable s₀ init t where
  keyPtr : t.g[20] = init.g[1]
  len : low t.g[21] = low init.g[3]
  msg : t.g[22] = init.g[2]

structure Running (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (n : Nat) (t : StateSnap) : Prop extends Core s₀ init t where
  stream : Stream t.V init.g[2] (stack init + 8#64) m (seed key) n t.g[23] (low t.g[24])

structure Done (s₀ : State) (init : StateSnap) (key : Bytes 32) (m : ByteArray)
    (t : StateSnap) : Prop extends Core s₀ init t where
  offset : t.g[8] = BitVec.ofNat 64 (64 * (m.size / 64))
  left : (low t.g[24]).toNat = m.size % 64
  bytes : Buffer t.V (t.g[22] + t.g[8]) (rest m)
  state : Buffer t.V (stack init + 8#64)
    (Sha.nativeState (consume m (seed key) (m.size / 64) (Nat.le_refl _)))

variable {s₀ : State} {init t u : StateSnap} {m : ByteArray}

theorem Core.same (h : Core s₀ init t) (sp : u.sp = t.sp) (v : u.V = t.V)
    (reg : ∀ i : Fin 31, 19 ≤ i.val → i.val ≠ 23 → i.val ≠ 24 → u.g[i.val] = t.g[i.val]) :
    Core s₀ init u := by
  have eq (i : Fin 31) (lo : 19 ≤ i.val) (x : i.val ≠ 23) (y : i.val ≠ 24) :=
    reg i lo x y
  refine ⟨⟨sp.trans h.sp, (eq 29 (by decide) (by decide) (by decide)).trans h.fp,
    (eq 19 (by decide) (by decide) (by decide)).trans h.dst, ?_, ?_⟩,
    (eq 20 (by decide) (by decide) (by decide)).trans h.keyPtr,
    (congrArg low (eq 21 (by decide) (by decide) (by decide))).trans h.len,
    (eq 22 (by decide) (by decide) (by decide)).trans h.msg⟩
  · rw [v]
    exact h.saved
  · rw [v]
    exact h.frame

theorem source (msg : Message s₀ init m) (h : Stable s₀ init t) :
    Buffer t.V init.g[2] (⟨m,rfl⟩ : Bytes m.size) :=
  fun i => (h.frame _ (msg.sep i i.isLt)).trans (msg.input i)

variable {key : Bytes 32} {n : Nat}

theorem messageBlock (msg : Message s₀ init m) (h : Running s₀ init key m n t)
    (hn : n < m.size / 64) : Readable s₀ init t.g[23] := by
  rw [h.stream.source]
  constructor
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact msg.normal _ (by omega)
  · have := msg.bound
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Nat.le_trans (by decide : 304 ≤ 608) (msg.sep _ (by omega))

variable (base : BitVec 64)

theorem beginRun (msg : Message s₀ init m) (h : Inner s₀ init key t) :
    Running s₀ init key m 0 (block4_out base t.g t.sp t.fl t.V) := by
  have core : Core s₀ init t := ⟨h.toStable,h.keyPtr,h.len,h.msg⟩
  obtain ⟨src,len⟩ := beginFull base t.g t.sp t.fl t.V
  refine ⟨core.same rfl rfl (fun i l a b => (saved base t.g t.sp t.fl t.V i l a b).1), ?_⟩
  rw [src,h.msg,len,h.len]
  exact Stream.start (source (t := t) msg h.toStable) h.state msg.count

theorem callSetup (h : Running s₀ init key m n t) :
    Running s₀ init key m n (block5_out base t.g t.sp t.fl t.V) := by
  have reg := beforeCall base t.g t.sp t.fl t.V
  refine ⟨h.toCore.same rfl rfl (fun i l _ _ => reg i l), ?_⟩
  rw [show (block5_out base t.g t.sp t.fl t.V).g[23] = t.g[23] from reg 23 (by decide),
    show (block5_out base t.g t.sp t.fl t.V).g[24] = t.g[24] from reg 24 (by decide)]
  exact h.stream

theorem step (msg : Message s₀ init m) (h : Running s₀ init key m n t)
    (hn : n < m.size / 64)
    (post : Result s₀ init t
      (Sha.compress (consume m (seed key) n h.stream.bound) (full m n hn)) u) :
    Running s₀ init key m (n+1) (block6_out base u.g u.sp u.fl u.V) := by
  have r := post.regs
  have core : Core s₀ init u :=
    ⟨post.toStable, (r 20 (by decide) (by decide)).trans h.keyPtr,
      (congrArg low (r 21 (by decide) (by decide))).trans h.len,
      (r 22 (by decide) (by decide)).trans h.msg⟩
  refine ⟨core.same rfl rfl (fun i l a b => (saved base u.g u.sp u.fl u.V i l a b).2.2.1), ?_⟩
  obtain ⟨p,c⟩ := cursors base u.g u.sp u.fl u.V
  rw [p,c,show u.g[23] = t.g[23] from r 23 (by decide) (by decide),
    show u.g[24] = t.g[24] from r 24 (by decide) (by decide)]
  refine h.stream.advance (h.stream.more.mpr hn) ?_ post.state
  intro j hj
  exact (post.frame _ (msg.sep j hj)).trans (h.frame _ (msg.sep j hj)).symm

theorem finish (msg : Message s₀ init m) (h : Running s₀ init key m n t)
    (last : n = m.size / 64) :
    Done s₀ init key m (block7_out base t.g t.sp t.fl t.V) := by
  have short : (low t.g[24]).toNat < 64 := by
    have := h.stream.more
    omega
  obtain ⟨data,remain,state⟩ := h.stream.finish short
  have len : (low t.g[21]).toNat = m.size := by rw [h.len,msg.count]
  have off := consumed base t.g t.sp t.fl t.V (by rw [len]; exact msg.length)
  rw [len] at off
  have core : Core s₀ init (block7_out base t.g t.sp t.fl t.V) :=
    h.toCore.same rfl rfl (fun i l a b => (saved base t.g t.sp t.fl t.V i l a b).2.2.2.1)
  refine ⟨core,off,?_,?_,state⟩
  · rw [atTail]
    exact remain
  · rw [core.msg,off,← last,← h.stream.source]
    exact data

theorem skipBlock (msg : Message s₀ init m) (h : Inner s₀ init key t)
    (short : m.size < 64) :
    Done s₀ init key m (block8_out base t.g t.sp t.fl t.V) := by
  have prev : Core s₀ init t := ⟨h.toStable,h.keyPtr,h.len,h.msg⟩
  have core : Core s₀ init (block8_out base t.g t.sp t.fl t.V) :=
    prev.same rfl rfl (fun i l a b => (saved base t.g t.sp t.fl t.V i l a b).2.2.2.2)
  obtain ⟨off,cnt⟩ := small base t.g t.sp t.fl t.V
  have zero : m.size / 64 = 0 := Nat.div_eq_of_lt short
  refine ⟨core, ?_, ?_, ?_, ?_⟩
  · rw [off,zero]
  · rw [cnt,h.len,msg.count,Nat.mod_eq_of_lt short]
  · rw [core.msg,off,BitVec.add_zero]
    have rd := rest_read (source (t := t) msg h.toStable)
    simp only [zero,Nat.mul_zero,BitVec.add_zero] at rd
    exact rd
  · simp only [zero]
    exact h.state

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Full
end
