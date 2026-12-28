/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableSlots
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue

open IsaWitness.Release.Export.SvebM1b (pair16)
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

private theorem outside (V : Bytes) (a : VA) (n : Nat) (f : Nat → BitVec 8)
    (ha : a.toNat + n ≤ (top - 48#64).toNat) (j : Nat) (hj : j < 16) :
    patch V a n f (top - 48#64 + BitVec.ofNat 64 j) = V (top - 48#64 + BitVec.ofNat 64 j) := by
  apply patch_outside
  rintro ⟨i,hi,eq⟩
  have lo : (top-48#64).toNat + 16 ≤ 2^55 := by decide +kernel
  have e := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at e
  omega

private theorem savedPair (V : Bytes) (j : Nat) (hj : j < 16) :
    b0_V_15 base registers top none V (top - 48#64 + BitVec.ofNat 64 j) =
      some ((pair16 0#64 env.ret).extractLsb' (8*j) 8) := by
  unfold b0_V_15 b0_V_14 b0_V_13 b0_V_12 b0_V_11
  simp only [baseOf_sp,(initRegs V).1]
  iterate 5 rw [outside _ _ _ _ (by decide +kernel) j hj]
  unfold b0_V_9
  simp only [baseOf_sp,(initRegs V).1,
    fun g => storeData_64_onGpr g 29#5 (by decide),
    fun g => storeData_64_onGpr g 30#5 (by decide),stpLE_eq_pair16]
  have e29 : (b0_g_8 base registers top none V)[(29#5).toNat] = 0#64 := by
    change (b0_g_8 base registers top none (fun _ => none))[(29#5).toNat] = 0#64
    decide +kernel
  have e30 : (b0_g_8 base registers top none V)[(30#5).toNat] = env.ret := by
    change (b0_g_8 base registers top none (fun _ => none))[(30#5).toNat] = env.ret
    decide +kernel
  rw [e29,e30]
  exact patch_inside (a := top - 48#64) (f := fun i => (pair16 0#64 env.ret).extractLsb' (8 * i) 8)
    hj (by decide)

theorem prologue (i : Fin 2) {Q : State → Prop} (k : ∀ t, ScanInv 0 t → Q t) :
    CtTableSelectRecorded.pre0 env scope base Q (start i) := by
  have h := firstLive i
  refine ⟨registers,top,none,bytes (start i),?_,⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩,
    frameSpan 12 16 (by decide),
    frameSpan 14 16 (by decide),
    frameSpan 10 16 (by decide),
    frameSpan 7 16 (by decide),
    frameSpan 5 16 (by decide),
    frameSpan 3 16 (by decide),
    frameSpan 1 16 (by decide),
    frameSpan 9 8 (by decide),
    h.frameWrite 9 8 (by decide),?_⟩
  · exact ⟨h.frameWrite 12 16 (by decide),beq_iff_eq.mpr (frameSpan 12 16 (by decide)).aligned,frameSP,
      h.frameWrite 14 16 (by decide),beq_iff_eq.mpr (frameSpan 14 16 (by decide)).aligned,frameSP,
      h.frameWrite 10 16 (by decide),beq_iff_eq.mpr (frameSpan 10 16 (by decide)).aligned,frameSP,
      h.frameWrite 7 16 (by decide),beq_iff_eq.mpr (frameSpan 7 16 (by decide)).aligned,frameSP,
      h.frameWrite 5 16 (by decide),beq_iff_eq.mpr (frameSpan 5 16 (by decide)).aligned,frameSP,
      h.frameWrite 3 16 (by decide),beq_iff_eq.mpr (frameSpan 3 16 (by decide)).aligned,frameSP,
      h.frameWrite 1 16 (by decide),beq_iff_eq.mpr (frameSpan 1 16 (by decide)).aligned,frameSP,
      (h.frameWrite 9 8 (by decide)).toWriteOK,beq_iff_eq.mpr (frameSpan 9 8 (by decide)).aligned,frameSP⟩
  intro t _ st
  simp only [block0State] at st
  have fill : Filled (b0_V_15 base registers top none (bytes (start i))) := by
    unfold b0_V_15 b0_V_14 b0_V_13 b0_V_12 b0_V_11 b0_V_9 b0_V_6 b0_V_2
    repeat apply Filled.patchAt
    exact h.present
  have live := h.next st.1 st.2.2.2.2 fill
  obtain ⟨sp,out,ptr,count⟩ := initRegs (bytes (start i))
  refine k t ⟨live,st.2.2.1.trans sp,?_,?_,?_,?_⟩
  · rw [st.2.1]; exact out
  · rw [st.2.1]; exact ptr
  · rw [st.2.1]; exact count
  have span : SpanAt scope (top - 48#64) 16 8 := frameSpan 10 16 (by decide)
  refine ⟨0#64,?_,fun j hj => live.normal _ (span.covers j hj),span.low⟩
  intro j hj
  exact (st.2.2.2.2 _ (low (span.covers j hj))).trans (savedPair _ j hj)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
