/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptMachine
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! The attempt prologue saves all twelve registers in the top 96 bytes. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaAttemptBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

open V (Same transfer putPair pairHere offPair outside Effect)

structure Saves (s : State) (w : Walk.Bytes) (sp : BitVec 64)
    (r : Vector (BitVec 64) 31) : Prop where
  at400 : ReadOK s w (sp + 400#64) 16 (SvebM1b.pair16 r[29] r[30])
  at416 : ReadOK s w (sp + 416#64) 16 (SvebM1b.pair16 r[28] r[27])
  at432 : ReadOK s w (sp + 432#64) 16 (SvebM1b.pair16 r[26] r[25])
  at448 : ReadOK s w (sp + 448#64) 16 (SvebM1b.pair16 r[24] r[23])
  at464 : ReadOK s w (sp + 464#64) 16 (SvebM1b.pair16 r[22] r[21])
  at480 : ReadOK s w (sp + 480#64) 16 (SvebM1b.pair16 r[20] r[19])

structure Frame (s : State) (v t : StateSnap) : Prop extends Live s v t where
  fp : t.g[29] = t.sp + 400#64
  out : t.g[19] = v.g[0]
  saves : Saves s t.V t.sp v.g

theorem Frame.after {k n : Nat} (h : Frame s v t) (e : Effect t k n u) (fit : k+n ≤ 400) :
    Frame s v u := by
  refine ⟨⟨e.sp.trans h.sp,?_⟩,?_,?_,?_⟩
  · intro q b
    refine (e.outside q ?_).trans (h.frame q b)
    rwa [h.sp,show v.sp - 496#64 + 496#64 = v.sp by bv_omega]
  · rw [e.sp]
    exact (e.regs 29 (by decide) (by decide)).trans h.fp
  · exact (e.regs 19 (by decide) (by decide)).trans h.out
  · rw [e.sp]
    constructor
    · exact transfer h.saves.at400 (e.locals 400 16 (by decide) (.inr (by omega)))
    · exact transfer h.saves.at416 (e.locals 416 16 (by decide) (.inr (by omega)))
    · exact transfer h.saves.at432 (e.locals 432 16 (by decide) (.inr (by omega)))
    · exact transfer h.saves.at448 (e.locals 448 16 (by decide) (.inr (by omega)))
    · exact transfer h.saves.at464 (e.locals 464 16 (by decide) (.inr (by omega)))
    · exact transfer h.saves.at480 (e.locals 480 16 (by decide) (.inr (by omega)))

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
  let v1 := putPair v.V (sp + 400#64) v.g[29] v.g[30]
  let v2 := putPair v1 (sp + 480#64) v.g[20] v.g[19]
  let v3 := putPair v2 (sp + 416#64) v.g[28] v.g[27]
  let v4 := putPair v3 (sp + 432#64) v.g[26] v.g[25]
  let v5 := putPair v4 (sp + 448#64) v.g[24] v.g[23]
  let v6 := putPair v5 (sp + 464#64) v.g[22] v.g[21]
  v6

theorem savesHere (v : StateSnap) (stack : ByteBudget E s sp 496) :
    Saves s (savesView v sp) sp v.g := by
  unfold savesView
  dsimp only
  constructor
  · refine transfer ?_ (separate _ sp _ _ 400 464 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 400 448 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 400 432 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 400 416 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 400 480 (by decide) (by decide) (by decide))
    exact pairHere stack 400 (by decide) _ _ _
  · refine transfer ?_ (separate _ sp _ _ 416 464 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 416 448 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 416 432 (by decide) (by decide) (by decide))
    exact pairHere stack 416 (by decide) _ _ _
  · refine transfer ?_ (separate _ sp _ _ 432 464 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 432 448 (by decide) (by decide) (by decide))
    exact pairHere stack 432 (by decide) _ _ _
  · refine transfer ?_ (separate _ sp _ _ 448 464 (by decide) (by decide) (by decide))
    exact pairHere stack 448 (by decide) _ _ _
  · exact pairHere stack 464 (by decide) _ _ _
  · refine transfer ?_ (separate _ sp _ _ 480 464 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 480 448 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 480 432 (by decide) (by decide) (by decide))
    refine transfer ?_ (separate _ sp _ _ 480 416 (by decide) (by decide) (by decide))
    exact pairHere stack 480 (by decide) _ _ _

attribute [local simp] block0_out b0_g_3 b0_g_5 b0_g_6 b0_g_8 b0_g_12 LogicalShift.Orr.operands

private theorem store (g : Vector (BitVec 64) 31) (i : BitVec 5) (hi : i.toNat < 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 i (KitL1.onGpr g) = g[i.toNat] := by
  simp [IsaWitness.Forms.Impl.LdstKit.storeData,KitL1.onGpr,Nat.ne_of_lt hi,hi]

def first (base : BitVec 64) (v : StateSnap) := block0_out base v.g v.sp v.fl v.V

theorem initialMem (base : BitVec 64) (v : StateSnap) :
    (first base v).V = savesView v (first base v).sp := by
  simp (disch := decide) [first,b0_V_11,b0_V_10,b0_V_9,b0_V_7,b0_V_4,b0_V_2,store,baseOf,savesView,putPair]
  <;> rfl

theorem entry (im : Code E base) (access : AttemptAccess E s v) :
    let t := first base v
    Contract E (pcAt base 0) (pcAt base 12) (atSnap s v) (atSnap s t) ∧
    Frame s v t ∧ t.g[0] = t.sp + 360#64 ∧ t.g[1] = v.g[1] ∧
    t.g[20] = v.g[3] ∧ t.g[21] = v.g[2] := by
  obtain ⟨run,sp,dst,src⟩ := attemptEntry im.good im.det base im.code v access.stack.toStackBudget
  refine ⟨run,⟨⟨sp,?_⟩,?_,?_,?_⟩,dst,src,?_⟩
  · intro q b
    apply attemptEntryFrame
    rintro ⟨j,hj,rfl⟩
    have bound := outside b 0 496 (by decide)
    simp at bound
    bv_omega
  · simp [first,KitL1.addSubImmU_val64] <;> rfl
  · simp (disch := decide) [first,moveX,read64]
  · have localFrame := access.stack.slice 207 496 (by decide)
    rw [show v.sp - 3808#64 + BitVec.ofNat 64 (16*207) = (first base v).sp by
      unfold first; rw [sp]; bv_omega] at localFrame
    rw [initialMem]
    exact savesHere v localFrame
  · simp (disch := decide) [first,moveX,read64]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
