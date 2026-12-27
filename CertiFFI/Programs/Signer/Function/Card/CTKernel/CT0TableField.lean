/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableFrame
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Function.CTKernel.EC
open CtFeCmovBlocks OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

private theorem subspan {p : VA} (h : SpanAt scope p 32 8)
    (off n : Nat) (fit : off+n ≤ 32) (al : off%8 = 0) :
    SpanAt scope (p + BitVec.ofNat 64 off) n 8 := by
  apply h.narrow off fit rfl
  have := h.aligned
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem outside {V : CertiFFI.Card.Walk.Bytes} {dst q : VA} {f : Nat → BitVec 8}
    (off : Nat) (fit : off+8 ≤ 32) (away : ¬ inRange dst 32 q) :
    patch V (dst + BitVec.ofNat 64 off) 8 f q = V q := by
  unfold patch
  split
  · rename_i lt
    apply False.elim
    apply away
    refine ⟨off + (q - (dst + BitVec.ofNat 64 off)).toNat,by omega,?_⟩
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc]
    bv_omega
  · rfl

private theorem untouched {j : Nat} (whereAt : j ≤ 1 ∨ 19 ≤ j) (i : Nat)
    (bounds : 8 ≤ i ∧ i ≤ 12) : i ≠ j := by omega

theorem fieldWP : FieldProof := by
  intro Q s dst src lr h d x r db sb wr k
  have d0 := subspan db 0 16 (by decide) (by decide)
  have d16 := subspan db 16 16 (by decide) (by decide)
  have w0 := subspan db 0 8 (by decide) (by decide)
  have w8 := subspan db 8 8 (by decide) (by decide)
  have w16 := subspan db 16 8 (by decide) (by decide)
  have w24 := subspan db 24 8 (by decide) (by decide)
  have s0 := subspan sb 0 8 (by decide) (by decide)
  have s8 := subspan sb 8 8 (by decide) (by decide)
  have s16 := subspan sb 16 8 (by decide) (by decide)
  have s24 := subspan sb 24 8 (by decide) (by decide)
  obtain ⟨a,b,r0⟩ := h.pair h.present d0
  obtain ⟨c,r2⟩ := h.word h.present s0
  have p10 : Filled (b0_V_10 leaf s.regs.gpr s.regs.SP_EL0 none (bytes s) a b c 0 0 0 0 0) := by
    unfold b0_V_10
    exact h.present.patchAt
  obtain ⟨e,r10⟩ := h.word p10 s8
  obtain ⟨f,g,r13⟩ := h.pair p10 d16
  have p15 : Filled (b0_V_15 leaf s.regs.gpr s.regs.SP_EL0 none (bytes s) a b c e f g 0 0) := by
    unfold b0_V_15
    exact p10.patchAt
  obtain ⟨i,r15⟩ := h.word p15 s16
  have p21 : Filled (b0_V_21 leaf s.regs.gpr s.regs.SP_EL0 none (bytes s) a b c e f g i 0) := by
    unfold b0_V_21
    exact p15.patchAt
  obtain ⟨l,r21⟩ := h.word p21 s24
  have p25 : Filled (b0_V_25 leaf s.regs.gpr s.regs.SP_EL0 none (bytes s) a b c e f g i l) := by
    unfold b0_V_25
    exact p21.patchAt
  let G := s.regs.gpr
  let S := s.regs.SP_EL0
  let V := bytes s
  have D0 : baseOf G S 0#5 = dst := d
  have S2 : baseOf (b0_g_2 leaf G S none V a b c e f g i l) S 1#5 = src := by
    rw [baseOf_gpr _ _ _ (by decide)]
    simp only [b0_g_2,b0_g_1]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact x
  have D9 : baseOf (b0_g_9 leaf G S none V a b c e f g i l) S 0#5 = dst := by
    rw [baseOf_gpr _ _ _ (by decide)]
    simp only [b0_g_9,b0_g_8,b0_g_7,b0_g_6,b0_g_5,b0_g_4,b0_g_3,b0_g_2,b0_g_1]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact d
  have S9 : baseOf (b0_g_9 leaf G S none V a b c e f g i l) S 1#5 = src := by
    rw [baseOf_gpr _ _ _ (by decide)]
    simp only [b0_g_9,b0_g_8,b0_g_7,b0_g_6,b0_g_5,b0_g_4,b0_g_3]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [baseOf_gpr _ _ _ (by decide)] at S2
    exact S2
  have D13 : baseOf (b0_g_13 leaf G S none V a b c e f g i l) S 0#5 = dst := by
    rw [baseOf_gpr _ _ _ (by decide)]
    simp only [b0_g_13,b0_g_12,b0_g_11]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [baseOf_gpr _ _ _ (by decide)] at D9
    exact D9
  have D14 : baseOf (b0_g_14 leaf G S none V a b c e f g i l) S 0#5 = dst := by
    rw [baseOf_gpr _ _ _ (by decide)]
    simp only [b0_g_14]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [baseOf_gpr _ _ _ (by decide)] at D13
    exact D13
  have S14 : baseOf (b0_g_14 leaf G S none V a b c e f g i l) S 1#5 = src := by
    rw [baseOf_gpr _ _ _ (by decide)]
    simp only [b0_g_14,b0_g_13,b0_g_12,b0_g_11]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [baseOf_gpr _ _ _ (by decide)] at S9
    exact S9
  have D20 : baseOf (b0_g_20 leaf G S none V a b c e f g i l) S 0#5 = dst := by
    rw [baseOf_gpr _ _ _ (by decide)]
    simp only [b0_g_20,b0_g_19,b0_g_18,b0_g_17,b0_g_16]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [baseOf_gpr _ _ _ (by decide)] at D14
    exact D14
  have S20 : baseOf (b0_g_20 leaf G S none V a b c e f g i l) S 1#5 = src := by
    rw [baseOf_gpr _ _ _ (by decide)]
    simp only [b0_g_20,b0_g_19,b0_g_18,b0_g_17,b0_g_16]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [baseOf_gpr _ _ _ (by decide)] at S14
    exact S14
  have D24 : baseOf (b0_g_24 leaf G S none V a b c e f g i l) S 0#5 = dst := by
    rw [baseOf_gpr _ _ _ (by decide)]
    simp only [b0_g_24,b0_g_23,b0_g_22]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [baseOf_gpr _ _ _ (by decide)] at D20
    exact D20
  refine ⟨G,S,none,V,a,b,c,e,f,g,i,l,?_,⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor
    all_goals first | rw [D0] | rw [S2] | rw [D9] | rw [S9] | rw [D13] | rw [D14] | rw [S14] | rw [D20] | rw [S20] | rw [D24]
    · exact r0
    · exact r2
    · exact beq_iff_eq.mpr s0.aligned
    · exact (wr 0 (by decide)).toWriteOK
    · exact beq_iff_eq.mpr w0.aligned
    · exact r10
    · exact beq_iff_eq.mpr s8.aligned
    · exact r13
    · exact (wr 8 (by decide)).toWriteOK
    · exact beq_iff_eq.mpr w8.aligned
    · exact r15
    · exact beq_iff_eq.mpr s16.aligned
    · exact (wr 16 (by decide)).toWriteOK
    · exact beq_iff_eq.mpr w16.aligned
    · exact r21
    · exact beq_iff_eq.mpr s24.aligned
    · exact (wr 24 (by decide)).toWriteOK
    · exact beq_iff_eq.mpr w24.aligned
  · rw [D0]; exact d0
  · rw [S2]; exact s0
  · rw [D9]; exact w0
  · rw [D9]; exact wr 0 (by decide)
  · rw [S9]; exact s8
  · rw [D13]; exact d16
  · rw [D14]; exact w8
  · rw [D14]; exact wr 8 (by decide)
  · rw [S14]; exact s16
  · rw [D20]; exact w16
  · rw [D20]; exact wr 16 (by decide)
  · rw [S20]; exact s24
  · rw [D24]; exact w24
  · rw [D24]; exact wr 24 (by decide)
  intro t _ post
  simp only [block0State] at post
  have kept (j : Fin 31) (hj : 19 ≤ j.val) : t.regs.gpr[j] = s.regs.gpr[j] := by
    rw [post.2.1]
    change (b0_g_24 leaf G S none V a b c e f g i l)[j.val] = G[j.val]
    unfold b0_g_24 b0_g_23 b0_g_22 b0_g_20 b0_g_19 b0_g_18 b0_g_17 b0_g_16 b0_g_14 b0_g_13
      b0_g_12 b0_g_11 b0_g_9 b0_g_8 b0_g_7 b0_g_6 b0_g_5 b0_g_4 b0_g_3 b0_g_2 b0_g_1
    repeat rw [getElem_setIfInBounds_ne _ j.isLt (untouched (.inr hj) _ (by decide))]
  refine ⟨(kept 30 (by decide)).trans r,?_⟩
  intro u ret walk
  have live := h.next post.1 post.2.2.2.2 p25
  refine k u (live.jump walk ret.frame) (ret.sp.trans post.2.2.1)
    (fun j hj => by rw [ret.gpr]; exact kept j hj) ?_
  intro q hq away
  refine (IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset u q).trans ((ret.frame q).trans ((post.2.2.2.2 q hq).trans ?_))
  unfold b0_V_25 b0_V_21 b0_V_15 b0_V_10
  rw [D24,D20,D14,D9]
  exact (outside 24 (by decide) away).trans ((outside 16 (by decide) away).trans
    ((outside 8 (by decide) away).trans (outside 0 (by decide) away)))

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
