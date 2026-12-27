/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableMiddle

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 700000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

open CertiFFI.Programs.Signer.Function.CTKernel.EC CtGeCmovBlocks
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
variable {s t : State} {i : Nat}
variable {Q : State → Prop}
open S3Rebuild S3RebuildCfg
theorem al8 {p : VA} {n : Nat} (a : SpanAt scope p n 8) : Mem.Store.isAligned p 8 = true := by
  unfold Mem.Store.isAligned
  have := a.aligned
  simp; omega

theorem leaveGroup (hi : i < 15) (h : Frame i s) (k : ∀ t, ScanInv i t → Q t) :
    seq (CtGeCmovRecorded.pre2 env scope base) (ret (CtTableSelectBlocks.pcAt base 22)) Q s := by
  have p : SpanAt scope (top - 120#64 + 64#64) 8 8 := stackSpan 4040 8 (by decide) (by decide)
  have q := rowSpan hi 64 8 (by decide) (by decide)
  have wr := h.live.budget.write 4040 8 (by decide)
  obtain ⟨a,ra⟩ := h.live.word h.live.present p
  obtain ⟨b,rb⟩ := h.live.word h.live.present q
  obtain ⟨c,rc⟩ := h.out
  obtain ⟨d,rd⟩ := h.lr
  obtain ⟨e,re⟩ := h.saved
  let g := s.regs.gpr
  let v := bytes s
  let sp := top - 176#64
  let lr := CtTableSelectBlocks.pcAt base 22
  have addr13 : baseOf (b2_g_13 base g sp none v a b c bottom (row i) d lr) sp 21#5 = top - 120#64 := by
    rw [baseOf_gpr _ _ 21#5 (by decide)]
    change (b2_g_13 _ _ _ _ _ _ _ _ _ _ _ _)[21] = _
    unfold b2_g_13
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h.dst
  have addr14 : baseOf (b2_g_14 base g sp none v a b c bottom (row i) d lr) sp 20#5 = row i := by
    rw [baseOf_gpr _ _ 20#5 (by decide)]
    change (b2_g_14 _ _ _ _ _ _ _ _ _ _ _ _)[20] = _
    unfold b2_g_14
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b2_g_13
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h.src
  have addr19 : baseOf (b2_g_19 base g sp none v a b c bottom (row i) d lr) sp 21#5 = top - 120#64 := by
    rw [baseOf_gpr _ _ 21#5 (by decide)]
    change (b2_g_19 _ _ _ _ _ _ _ _ _ _ _ _)[21] = _
    unfold b2_g_19
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b2_g_18
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b2_g_17
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b2_g_16
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b2_g_15
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b2_g_14
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b2_g_13
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h.dst
  let u := b2_V_20 base g sp none v a b c bottom (row i) d lr
  have eq : ∀ x, ¬ inRange (top - 120#64 + 64#64) 8 x → u x = bytes s x := by
    intro x hx
    unfold u b2_V_20
    rw [addr19,show LoadStore.StrImmU.offset ⟨1,8,21,8⟩ = 64#64 by decide,
      show IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz ⟨1,8,21,8⟩) = 8 by decide,
      patch_outside hx]
  have al : (sp != ArmFull.Functions.Align_bits sp 16) = false := by decide +kernel
  refine ⟨g,sp,none,v,a,b,c,bottom,row i,d,lr,?_,⟨Walks.refl _,rfl,h.sp,trivial,fun _ _=>rfl⟩,
    ?_,?_,?_,?_,?_,?_,stackSpan 3920 16 (by decide) (by decide),?_⟩
  · refine ⟨?_,?_,?_,?_,?_,fun _ => al,?_,?_,?_,?_,fun _ => al,al,?_⟩
    · rw [addr13]; exact ra
    · rw [addr13]; exact al8 p
    · rw [addr14]; exact rb
    · rw [addr14]; exact al8 q
    · rw [baseOf_sp,show sp + LoadStore.LdpOffset.offset ⟨1,4,19,31,20⟩ = top-144#64 by decide +kernel]; exact rc
    · rw [addr19]; exact wr.1
    · rw [addr19]; exact al8 p
    · rw [baseOf_sp,show sp + LoadStore.LdrImmU.offset ⟨1,2,31,21⟩ = top-160#64 by decide +kernel]
      refine ⟨?_,h.ptr.normal,h.ptr.low⟩
      intro j hj
      exact (eq _ (avoid hj h.ptr.low p.low (by decide +kernel))).trans (h.ptr.bytes j hj)
    · rw [baseOf_sp]; unfold sp; decide +kernel
    · refine ⟨?_,rd.normal,rd.low⟩
      intro j hj
      exact (eq _ (avoid hj rd.low p.low (by decide +kernel))).trans (rd.bytes j hj)
  · rw [addr13]; exact p
  · rw [addr14]; exact q
  · rw [baseOf_sp]; exact stackSpan 3952 16 (by decide) (by decide)
  · rw [addr19]; exact p
  · rw [addr19]; exact wr
  · rw [baseOf_sp]; exact stackSpan 3936 8 (by decide) (by decide)
  intro t _ st
  simp only [block2State] at st
  have l := h.live.next st.1 st.2.2.2.2 h.live.present.patchAt
  have a' : ScanInv i t := by
    refine ⟨l,by rw [st.2.2.1]; unfold b2_sp_22; decide +kernel,?_,?_,?_,e,?_,fun j hj => st.1.normal (re.normal j hj),re.low⟩
    · rw [st.2.1]; unfold b2_g_22 b2_g_21 b2_g_19 b2_g_18 b2_g_17 b2_g_16
      repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      rw [getElem_setIfInBounds_eq _ (by decide)]
    · rw [st.2.1]; unfold b2_g_22 b2_g_21
      repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      rw [getElem_setIfInBounds_eq _ (by decide)]
      exact loadVal_64_id _
    · rw [st.2.1]; unfold b2_g_22 b2_g_21 b2_g_19 b2_g_18 b2_g_17 b2_g_16 b2_g_15 b2_g_14 b2_g_13
      repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact h.count
    · intro j hj
      have hu := low ((stackSpan 4048 16 (by decide) (by decide)).covers j hj)
      exact (st.2.2.2.2 _ hu).trans ((eq _ (avoid hj re.low p.low (by decide +kernel))).trans (re.bytes j hj))
  refine ⟨?_,?_⟩
  · rw [st.2.1]; unfold b2_g_22; rw [getElem_setIfInBounds_eq _ (by decide)]
  intro z rp w
  apply k
  refine advance a' ⟨rp.sp.trans a'.sp,?_,?_⟩ ?_ w
    (fun q _ => (IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset z q).trans (rp.frame q))
  all_goals rw [rp.gpr]; first | exact a'.ptr | exact a'.count | exact a'.out
end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
