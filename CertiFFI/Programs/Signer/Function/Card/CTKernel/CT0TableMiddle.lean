/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableFrame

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
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

open CertiFFI.Programs.Signer.Function.CTKernel.EC CtGeCmovBlocks
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
variable {s t : State} {i : Nat}
variable {Q : State → Prop}

theorem invoke (f : FieldProof) (hi : i < 15) (h : Frame i s) (off : Nat)
    (fit : off+32 ≤ 64) (al : off%8 = 0)
    (d : s.regs.gpr[0] = top - 120#64 + BitVec.ofNat 64 off)
    (x : s.regs.gpr[1] = row i + BitVec.ofNat 64 off)
    (imm : BitVec 26) (lr : VA) (pc : s.regs._PC + 4#64 = lr)
    (k : ∀ t, Frame i t → Q t) : seq (bl imm) (field env scope leaf lr) Q s := by
  intro t bp w
  have l := h.live.jump w bp.frame
  have a : Frame i t := by
    refine h.carry l bp.sp ?_ ?_ ?_ (fun q _ _ =>
      (IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset t q).trans (bp.frame q))
    all_goals rw [bp.gpr]; simp
  have db : SpanAt scope (top - 120#64 + BitVec.ofNat 64 off) 32 8 := by
    have b := stackSpan (3976 + off) 32 (by omega) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at b
    exact b
  refine f l ?_ ?_ ?_ db (rowSpan hi off 32 (by omega) al) ?_ ?_
  · rw [bp.gpr]; simp; exact d
  · rw [bp.gpr]; simp; exact x
  · rw [bp.gpr]; simp; exact pc
  · intro j hj
    have b := l.budget.write (3976 + off + j) 8 (by omega)
    rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc] at b
    exact b
  intro u lu sp g eq
  apply k
  refine a.carry lu sp (g 21 (by decide)) (g 20 (by decide)) (g 22 (by decide)) ?_
  intro q hu nq
  apply eq q hu
  rintro ⟨j,hj,e⟩
  exact nq ⟨off+j,by omega,by rw [e,BitVec.add_assoc,BitVec.ofNat_add]⟩

theorem middle (f : FieldProof) (hi : i < 15) (h : Frame i s)
    (k : ∀ t, Frame i t → Q t) :
    seq (CtGeCmovRecorded.pre1 env scope base) (seq (bl 727) (field env scope leaf (gp base 12))) Q s := by
  refine ⟨s.regs.gpr,s.regs.SP_EL0,none,bytes s,⟨trivial⟩,⟨Walks.refl _,rfl,rfl,trivial,fun _ _=>rfl⟩,?_⟩
  intro t pc st
  simp only [block1State] at st
  have a : Frame i t := by
    refine h.carry (h.live.next st.1 st.2.2.2.2 h.live.present) st.2.2.1 ?_ ?_ ?_
      (fun q hu _ => st.2.2.2.2 q hu)
    all_goals rw [st.2.1,b1_g_11,b1_g_10,b1_g_9]; repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
  refine invoke f hi a 32 (by decide) (by decide) ?_ ?_ _ _ ?_ k
  · rw [st.2.1,b1_g_11,getElem_setIfInBounds_ne _ (by decide) (by decide),
      b1_g_10,getElem_setIfInBounds_ne _ (by decide) (by decide),b1_g_9,
      getElem_setIfInBounds_eq _ (by decide),addImm_gpr_val _ _ _ 0 21 32 (by decide)]
    change s.regs.gpr[21] + _ = _
    rw [h.dst]; rfl
  · rw [st.2.1,b1_g_11,getElem_setIfInBounds_ne _ (by decide) (by decide),b1_g_10,
      getElem_setIfInBounds_eq _ (by decide),addImm_gpr_val _ _ _ 1 20 32 (by decide)]
    change (b1_g_9 _ _ _ _ _)[20] + _ = _
    rw [b1_g_9,getElem_setIfInBounds_ne _ (by decide) (by decide),h.src]; rfl
  · rw [pc.1]; decide +kernel
end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
