/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtSha256CompressBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Frame
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Input
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Native
public import CertiFFI.Card.Walk.Counter
public import CertiFFI.Card.Walk.WordResult

/-! Common invariants carried across the three generated compression loops. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Compression
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
open Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtSha256CompressBlocks
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView

structure Call where
  init : StateSnap
  s₀ : State
  state : Sha256State
  msg : Bytes 64
  ptr : BitVec 64
  keys : View

namespace Call
def dst (c : Call) := c.init.g[0]
def src (c : Call) := c.init.g[1]
def stack (c : Call) := c.init.sp - 304#64
end Call

def Normal (s₀ : State) (p : BitVec 64) (n : Nat) : Prop :=
  ∀ j, j < n → IsaWitness.Release.Export.ReadReadyView.NormalLeaf
    (seeReset s₀) (p + BitVec.ofNat 64 j)

def Outside (c : Call) (q : BitVec 64) : Prop := 304 ≤ (q - c.stack).toNat

structure Requirements (E : Env) (base : BitVec 64) (c : Call) : Prop where
  slots : Expansion.Slots E c.s₀ c.stack
  saves : Frame.Slots E c.s₀ c.stack
  input : Buffer c.init.V c.src c.msg
  native : Buffer c.init.V c.dst (Sha.nativeState c.state)
  srcNormal : Normal c.s₀ c.src 64
  dstNormal : Normal c.s₀ c.dst 32
  srcLow : c.src.toNat + 64 ≤ 2 ^ 55
  dstLow : c.dst.toNat + 32 ≤ 2 ^ 55
  srcAlign : ∀ i, i < 16 → Mem.Store.isAligned (c.src + BitVec.ofNat 64 (4 * i)) 4 = true
  dstAlign : ∀ i, i < 4 → Mem.Store.isAligned (c.dst + BitVec.ofNat 64 (8 * i)) 8 = true
  dstWrite : ∀ i, i < 4 → WriteOK E c.s₀ (c.dst + BitVec.ofNat 64 (8 * i)) 8
  srcSep : ∀ i, i < 64 → Outside c (c.src + BitVec.ofNat 64 i)
  dstSep : ∀ i, i < 32 → Outside c (c.dst + BitVec.ofNat 64 i)
  keySep : ∀ i, i < 256 → Outside c (c.ptr + BitVec.ofNat 64 i)
  table : Table c.keys
  keyRead : ∀ i, i < 64 → ReadOK c.s₀ c.init.V (c.ptr + BitVec.ofNat 64 (4 * i)) 4 (c.keys i)
  keyAlign : ∀ i, i < 64 → Mem.Store.isAligned (c.ptr + BitVec.ofNat 64 (4 * i)) 4 = true
  relocated : ∀ t : StateSnap, (Setup.out base t.g t.sp t.fl t.V c.state).g[16] = c.ptr

structure Live (c : Call) (t : StateSnap) : Prop where
  sp : t.sp = c.stack
  dst : t.g[0] = c.dst
  regs : ∀ i : Fin 31, 24 ≤ i.val → t.g[i.val] = c.init.g[i.val]
  saved : Output.Saved c.s₀ t.V t.sp c.init.g
  outside : ∀ q, Outside c q → t.V q = c.init.V q

structure Post (c : Call) (t : StateSnap) : Prop where
  state : Buffer t.V c.dst (Sha.nativeState (Sha.compress c.state c.msg))
  sp : t.sp = c.init.sp
  regs : ∀ i : Fin 31, 19 ≤ i.val → t.g[i.val] = c.init.g[i.val]
  outside : ∀ q, Outside c q → 32 ≤ (q - c.dst).toNat → t.V q = c.init.V q

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem Live.next (h : Live c t) (sp : u.sp = t.sp)
    (regs : ∀ i : Fin 31, i.val = 0 ∨ 24 ≤ i.val → u.g[i.val] = t.g[i.val])
    (same : ∀ q, 256 ≤ (q - t.sp).toNat → u.V q = t.V q) : Live c u := by
  refine ⟨sp.trans h.sp, (regs ⟨0, by decide⟩ (.inl rfl)).trans h.dst,
    fun i hi => (regs i (.inr hi)).trans (h.regs i hi), ?_, ?_⟩
  · rw [sp]
    exact h.saved.transfer fun q lo _ => same q lo
  · intro q hq
    rw [same q, h.outside q hq]
    rw [h.sp]
    exact Nat.le_trans (by decide : 256 ≤ 304) hq

theorem far (p q : BitVec 64) (i : Nat) (hi : i < 64) (hq : 256 ≤ (q - p).toNat) :
    4 ≤ (q - (p + BitVec.ofNat 64 (4 * i))).toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at hq ⊢
  omega

def Loading (c : Call) (n : Nat) (t : StateSnap) :=
  Live c t ∧ Input.Progress c.src c.msg n t
def ExpandingWords (c : Call) (n : Nat) (t : StateSnap) :=
  Live c t ∧ Expansion.Progress c.msg n t
def Running (c : Call) (n : Nat) (t : StateSnap) :=
  Live c t ∧ Rounds.Progress c.state c.msg c.ptr n t
def Finished (c : Call) (t : StateSnap) :=
  Live c t ∧ Output.result t.g = lanes (Sha.compress c.state c.msg)

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

theorem enter (h : Requirements E base c) :
    Loading c 0 (block0_out base c.init.g c.init.sp c.init.fl c.init.V) := by
  have he := Frame.allocated base c.init.g c.init.sp c.init.fl c.init.V
  refine ⟨⟨he, Frame.untouched _ _ _ _ _ ⟨0, by decide⟩ (by decide) (by decide),
    fun i hi => Frame.untouched _ _ _ _ _ i (by omega) (by omega), ?_,
    fun q hq => Frame.frame _ _ _ _ _ q hq⟩, Input.start ..⟩
  rw [show (block0_out base c.init.g c.init.sp c.init.fl c.init.V).sp = c.stack from he]
  exact Frame.saved _ _ _ _ _ h.saves

theorem load (i : Fin 16) (h : Loading c i.val ⟨g,sp,fl,V⟩) :
    Loading c (i.val+1) (block1_out base g sp fl V (inputLE c.msg i)) := by
  refine ⟨h.1.next rfl ?_ ?_, (Input.advance _ _ _ _ _ _ _ i h.2).1⟩
  · intro j hj
    exact Input.untouched _ _ _ _ _ _ j (by omega) (by omega) (by omega) (by omega)
  · intro q hq
    apply Input.frame
    have addr : g[8] = sp + BitVec.ofNat 64 (4 * i.val) := h.2.dst
    rw [addr]
    exact far _ _ _ (by omega) hq

theorem loaded (h : Loading c 16 ⟨g,sp,fl,V⟩) :
    ExpandingWords c 0 (block2_out base g sp fl V (scheduleView c.msg 0)) := by
  refine ⟨h.1.next rfl ?_ (fun _ _ => rfl), Expansion.start _ _ _ _ _ _ h.2.words⟩
  intro i hi
  exact (Expansion.untouched base g sp fl V (scheduleView c.msg 0) 0 0 i (by omega)).1

theorem expand (n : Nat) (hn : n < 48) (h : ExpandingWords c n ⟨g,sp,fl,V⟩) :
    ExpandingWords c (n+1) (Expansion.out base g sp fl V c.msg n) := by
  refine ⟨h.1.next rfl ?_ ?_, (Expansion.advance _ _ _ _ _ _ _ hn h.2).1⟩
  · intro i hi
    exact (Expansion.untouched _ _ _ _ _ _ _ _ i (by omega)).2
  · intro q hq
    apply Expansion.frame
    have ptr : g[10] = sp := h.2.start
    have off : g[9] = BitVec.ofNat 64 (4 * (n+16)) := h.2.off
    rw [ptr, off]
    exact far _ _ _ (by omega) hq

theorem setup (hr : Requirements E base c) (h : ExpandingWords c 48 ⟨g,sp,fl,V⟩) :
    Running c 0 (Setup.out base g sp fl V c.state) := by
  refine ⟨h.1.next rfl (Setup.untouched base g sp fl V c.state) (fun _ _ => rfl), ?_⟩
  have hp : (Setup.out base g sp fl V c.state).g[16] = c.ptr :=
    hr.relocated ⟨g,sp,fl,V⟩
  rw [← hp]
  exact Setup.start _ _ _ _ _ _ _ h.2.words

def roundOut (c : Call) (n : Nat) :=
  block5_out base g sp fl V (c.keys n) (scheduleView c.msg n)

theorem round (hr : Requirements E base c) (n : Nat) (hn : n < 64)
    (h : Running c n ⟨g,sp,fl,V⟩) :
    Running c (n+1) (roundOut base g sp fl V c n) := by
  exact ⟨h.1.next rfl (Rounds.untouched base g sp fl V (c.keys n) (scheduleView c.msg n)) (fun _ _ => rfl),
    (Rounds.advance _ _ _ _ _ _ _ _ _ _ hn hr.table h.2).1⟩

theorem last (hr : Requirements E base c) (h : Running c 63 ⟨g,sp,fl,V⟩) :
    Finished c (roundOut base g sp fl V c 63) := by
  exact ⟨(round _ _ _ _ _ hr 63 (by decide) h).1,
    Rounds.result base g sp fl V _ _ _ _ hr.table h.2⟩

theorem exitPost (h : Finished c ⟨g,sp,fl,V⟩) :
    Post c (Output.out base g sp fl V c.init.g) := by
  have dst : g[0] = c.dst := h.1.dst
  have stk : sp = c.init.sp - 304#64 := h.1.sp
  obtain ⟨sp',r19,r20,r21,r22,r23,r29⟩ := Output.restore base g sp fl V c.init.g
  constructor
  · rw [← dst]
    exact Output.native _ _ _ _ _ _ _ _ h.2
  · rw [sp', stk]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · intro i hi
    by_cases rest : 24 ≤ i.val ∧ i.val ≠ 29
    · rw [Output.untouched _ _ _ _ _ _ i rest.1 rest.2]
      exact h.1.regs i rest.1
    · have cases : i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨
          i.val = 29 := by omega
      rcases cases with h|h|h|h|h|h <;> simp only [h]
      · exact r19
      · exact r20
      · exact r21
      · exact r22
      · exact r23
      · exact r29
  · intro q hq hd
    rw [Output.frame _ _ _ _ _ _ _ (by rw [dst]; exact hd)]
    exact h.1.outside q hq

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Compression
end
