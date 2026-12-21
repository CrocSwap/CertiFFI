/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyAccess
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! The verifier prologue saves four pairs. X24 through X27 are never changed. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaVerifyKeyBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

structure Live (s : State) (v t : StateSnap) : Prop extends EndState s v t where
  fp : t.g[29] = t.sp + 432#64

theorem Live.stack (h : Live s v t) (a : VerifyAccess E s v) : ByteBudget E s t.sp 496 := by
  have localFrame := a.stack.slice 207 496 (by decide)
  rw [show v.sp - 3808#64 + BitVec.ofNat 64 (16*207) = t.sp by rw [h.sp]; bv_omega] at localFrame
  exact localFrame

theorem Live.step (h : Live s v t) (sp : u.sp = t.sp)
    (regs : ∀ i : Fin 31, 24 ≤ i.val → i.val < 28 ∨ i.val = 29 → u.g[i.val] = t.g[i.val])
    (saved : Same t.V u.V (t.sp + 432#64) 64)
    (frame : ∀ q, beyond v.sp q → u.V q = t.V q) : Live s v u := by
  refine ⟨⟨sp.trans h.sp,?_,?_,fun q b => (frame q b).trans (h.frame q b)⟩,?_⟩
  · rw [sp]; exact h.saves.move saved
  · exact fun i lo hi => (regs i lo (.inl hi)).trans (h.regs i lo hi)
  · rw [sp]; exact (regs 29 (by decide) (by decide)).trans h.fp

theorem Live.write (h : Live s v t) (r : Restored t u) (k : Nat) (fit : k+32 ≤ 432)
    (a : Limbs4) (mem : u.V = put t.V (t.sp + BitVec.ofNat 64 k) a) : Live s v u := by
  apply h.step r.sp (fun i lo hi => r.regs i (by omega) (by omega))
  · rw [mem]
    exact putOther t.V t.sp a k 432 64 (by omega) (by decide) (by omega)
  · intro q b
    rw [mem,h.sp]
    exact offPut a (outside b k 32 (by omega))

private theorem separate (v : Walk.Bytes) (sp a b : BitVec 64) (i k : Nat)
    (hi : i+16 ≤ 496) (hk : k+16 ≤ 496) (sep : i+16 ≤ k ∨ k+16 ≤ i) :
    Same v (putPair v (sp + BitVec.ofNat 64 k) a b) (sp + BitVec.ofNat 64 i) 16 := by
  intro j hj
  apply offPair
  rw [show sp + BitVec.ofNat 64 i + BitVec.ofNat 64 j - (sp + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 (i+j) - BitVec.ofNat 64 k by rw [BitVec.ofNat_add]; bv_omega,
    BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

def savesView (v : StateSnap) (sp : BitVec 64) :=
  let v1 := putPair v.V (sp + 432#64) v.g[29] v.g[30]
  let v2 := putPair v1 (sp + 480#64) v.g[20] v.g[19]
  let v3 := putPair v2 (sp + 448#64) v.g[28] v.g[23]
  putPair v3 (sp + 464#64) v.g[22] v.g[21]

theorem savesHere (v : StateSnap) (stack : ByteBudget E s sp 496) :
    Saves s (savesView v sp) sp v.g := by
  unfold savesView
  dsimp only
  constructor
  · refine transfer ?_ (separate _ sp _ _ 432 464 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 432 448 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 432 480 (by decide) (by decide) (by decide))
    exact pairHere stack 432 (by decide) _ _ _
  · refine transfer ?_ (separate _ sp _ _ 448 464 (by decide) (by decide) (by decide))
    exact pairHere stack 448 (by decide) _ _ _
  · exact pairHere stack 464 (by decide) _ _ _
  · refine transfer ?_ (separate _ sp _ _ 480 464 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 480 448 (by decide) (by decide) (by decide))
    exact pairHere stack 480 (by decide) _ _ _

attribute [local simp] block0_out b0_g_3 b0_g_5 b0_g_6 b0_g_7 b0_g_9 LogicalShift.Orr.operands

private theorem store (g : Vector (BitVec 64) 31) (i : BitVec 5) (hi : i.toNat < 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 i (KitL1.onGpr g) = g[i.toNat] := by
  simp [IsaWitness.Forms.Impl.LdstKit.storeData,KitL1.onGpr,Nat.ne_of_lt hi,hi]

def first (base : BitVec 64) (v : StateSnap) := block0_out base v.g v.sp v.fl v.V

theorem initialMem (base : BitVec 64) (v : StateSnap) :
    (first base v).V = savesView v (first base v).sp := by
  simp (disch := decide) [first,b0_V_10,b0_V_8,b0_V_4,b0_V_2,store,baseOf,savesView,putPair]
  <;> rfl

theorem entry (im : Code E base) (access : VerifyAccess E s v) :
    let t := first base v
    Contract E (start base) (pcAt base 10) (atSnap s v) (atSnap s t) ∧
    Live s v t ∧ t.g[0] = t.sp + 400#64 ∧ t.g[1] = v.g[0] ∧
    t.g[19] = v.g[1] ∧ t.g[20] = v.g[2] := by
  obtain ⟨run,sp,dst,src⟩ := verifyKeyEntry im.good im.det base im.code v access.stack.toStackBudget
  refine ⟨run,⟨⟨sp,?_,?_,?_⟩,?_⟩,dst,src,?_⟩
  · have localFrame := access.stack.slice 207 496 (by decide)
    rw [show v.sp - 3808#64 + BitVec.ofNat 64 (16*207) = (first base v).sp by
      unfold first; rw [sp]; bv_omega] at localFrame
    rw [initialMem]
    exact savesHere v localFrame
  · intro i lo hi
    simp (disch := omega) [first]
  · intro q b
    apply verifyKeyEntryFrame
    rintro ⟨j,hj,rfl⟩
    have bound := outside b 0 496 (by decide)
    simp at bound
    bv_omega
  · simp [first,KitL1.addSubImmU_val64] <;> rfl
  · simp (disch := decide) [first,moveX,read64]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
