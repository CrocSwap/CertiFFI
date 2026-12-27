/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableSlots
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Function.CTKernel.EC
open CtTableSelectBlocks CtTableSelectRecorded OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem epilogue {t : State} (h : ScanInv 15 t) :
    CtTableSelectRecorded.pre3 env scope base (fun s => s.regs.gpr[30] = env.ret) t := by
  obtain ⟨a,b,r26⟩ := h.live.pair h.live.present (frameSpan 5 16 (by decide))
  obtain ⟨c,r27⟩ := h.live.word h.live.present (frameSpan 9 8 (by decide))
  obtain ⟨d,e,r28⟩ := h.live.pair h.live.present (frameSpan 12 16 (by decide))
  obtain ⟨f,r29⟩ := h.saved
  have sp29 : top - 48#64 = top - 128#64 + 80#64 := by decide +kernel
  rw [sp29] at r29
  have p31 : Filled (b3_V_31 base t.regs.gpr (top - 128#64) none (bytes t)
      a b c d e f env.ret 0 0 0 0 0 0 0 0) := by
    unfold b3_V_31
    exact h.live.present.patchAt
  obtain ⟨a31,b31,r31⟩ := h.live.pair p31 (frameSpan 7 16 (by decide))
  have p33 : Filled (b3_V_33 base t.regs.gpr (top - 128#64) none (bytes t)
      a b c d e f env.ret a31 b31 0 0 0 0 0 0) := by
    unfold b3_V_33
    exact p31.patchAt
  obtain ⟨a33,b33,r33⟩ := h.live.pair p33 (frameSpan 1 16 (by decide))
  have p36 : Filled (b3_V_36 base t.regs.gpr (top - 128#64) none (bytes t)
      a b c d e f env.ret a31 b31 a33 b33 0 0 0 0) := by
    unfold b3_V_36 b3_V_35
    exact p33.patchAt.patchAt
  obtain ⟨a36,b36,r36⟩ := h.live.pair p36 (frameSpan 3 16 (by decide))
  have p38 : Filled (b3_V_38 base t.regs.gpr (top - 128#64) none (bytes t)
      a b c d e f env.ret a31 b31 a33 b33 a36 b36 0 0) := by
    unfold b3_V_38
    exact p36.patchAt
  obtain ⟨a38,b38,r38⟩ := h.live.pair p38 (frameSpan 14 16 (by decide))
  refine ⟨t.regs.gpr,top - 128#64,none,bytes t,a,b,c,d,e,f,env.ret,a31,b31,a33,b33,a36,b36,a38,b38,
    ?_,⟨.refl _,rfl,h.sp,trivial,fun _ _ => rfl⟩,
    frameSpan 5 16 (by decide),frameSpan 9 8 (by decide),
    frameSpan 12 16 (by decide),frameSpan 10 16 (by decide),
    ?_,frameSpan 7 16 (by decide),?_,?_,frameSpan 1 16 (by decide),
    ?_,?_,frameSpan 3 16 (by decide),?_,frameSpan 14 16 (by decide),?_⟩
  case refine_1 =>
    refine ⟨r26,frameSP,r27,beq_iff_eq.mpr (frameSpan 9 8 (by decide)).aligned,frameSP,
      r28,frameSP,r29,frameSP,?_,?_,r31,frameSP,?_,?_,r33,frameSP,?_,?_,?_,?_,
      r36,frameSP,?_,?_,r38,frameSP⟩
    all_goals
      rw [baseOf_gpr _ _ 19#5 (by decide)]
      simp only [b3_g_37,b3_g_34,b3_g_32,b3_g_30,b3_g_29,b3_g_28,b3_g_27]
      repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      rw [show t.regs.gpr[(19#5).toNat] = bottom from h.out]
    · exact h.live.budget.write 32 16 (by decide)
    · exact beq_iff_eq.mpr (slotSpan 4 16 (by decide)).aligned
    · exact (h.live.budget.write 48 8 (by decide)).toWriteOK
    · exact beq_iff_eq.mpr (slotSpan 6 8 (by decide)).aligned
    · exact h.live.budget.write 56 16 (by decide)
    · exact beq_iff_eq.mpr (slotSpan 7 16 (by decide)).aligned
    · exact h.live.budget.write 0 16 (by decide)
    · exact beq_iff_eq.mpr (slotSpan 0 16 (by decide)).aligned
    · exact h.live.budget.write 16 16 (by decide)
    · exact beq_iff_eq.mpr (slotSpan 2 16 (by decide)).aligned
  case refine_8 =>
    intro s _ st
    simp only [block3State] at st
    rw [st.2.1]
    unfold b3_g_39 b3_g_37 b3_g_34 b3_g_32 b3_g_30
    iterate 8 rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide)]
  all_goals
    rw [baseOf_gpr _ _ 19#5 (by decide)]
    simp only [b3_g_37,b3_g_34,b3_g_32,b3_g_30,b3_g_29,b3_g_28,b3_g_27]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [show t.regs.gpr[(19#5).toNat] = bottom from h.out]
  · exact slotSpan 4 16 (by decide)
  · exact slotSpan 6 8 (by decide)
  · exact h.live.budget.write 48 8 (by decide)
  · exact slotSpan 7 16 (by decide)
  · exact slotSpan 0 16 (by decide)
  · exact slotSpan 2 16 (by decide)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
