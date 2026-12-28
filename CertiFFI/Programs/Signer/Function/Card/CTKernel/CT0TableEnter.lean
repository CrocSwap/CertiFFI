/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableMiddle

open IsaWitness.Release.Export.SvebM1b (pair16)
open IsaWitness.Release.Export.KitMem (Untagged)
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
theorem enterGroup (h : ScanInv i s) (d : s.regs.gpr[0] = top - 120#64)
    (x : s.regs.gpr[1] = row i) (lr : s.regs.gpr[30] = CtTableSelectBlocks.pcAt base 22)
    (k : ∀ t, Frame i t → t.regs.gpr[0] = top - 120#64 → t.regs.gpr[1] = row i →
      t.regs._PC = gp base 7 → Q t) : CtGeCmovRecorded.pre0 env scope base Q s := by
  have w0 := h.live.budget.write 3920 16 (by decide)
  have w1 := h.live.budget.write 3936 8 (by decide)
  have w4 := h.live.budget.write 3952 16 (by decide)
  have p0 : SpanAt scope (top-176#64) 16 8 := stackSpan 3920 16 (by decide) (by decide)
  have p1 : SpanAt scope (top-160#64) 8 8 := stackSpan 3936 8 (by decide) (by decide)
  have p4 : SpanAt scope (top-144#64) 16 8 := stackSpan 3952 16 (by decide) (by decide)
  refine ⟨s.regs.gpr,top-128#64,none,bytes s,?_,⟨Walks.refl _,rfl,h.sp,trivial,fun _ _ => rfl⟩,
    p0,w0,(by rw [baseOf_sp,b0_sp_1]; exact p1),w1,(by rw [baseOf_sp,b0_sp_1]; exact p4),?_⟩
  · have a : stackOK (top-176#64) 31#5 := by intro _; decide +kernel
    exact ⟨by decide +kernel,w0.1,by decide +kernel,w1.1,by rw [baseOf_sp,b0_sp_1]; decide +kernel,
      a,w4,by rw [baseOf_sp,b0_sp_1]; decide +kernel,a⟩
  intro t pc st
  simp only [block0State] at st
  have l := h.live.next st.1 st.2.2.2.2 h.live.present.patchAt.patchAt.patchAt
  have g := st.2.1
  let v := bytes s
  let r := s.regs.gpr
  let sp := top - 128#64
  have r0 : t.regs.gpr[0] = top-120#64 := by
    rw [g,b0_g_7,b0_g_6,b0_g_4,b0_g_3]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact d
  have r1 : t.regs.gpr[1] = row i := by
    rw [g,b0_g_7,b0_g_6,b0_g_4,b0_g_3]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact x
  have m : ∀ q, Untagged q → bytes t q =
      patch (patch (patch v (top-176#64) 16
        (fun j => (pair16 r[29] (CtTableSelectBlocks.pcAt base 22)).extractLsb' (8*j) 8))
        (top-160#64) 8 (fun j => (row i).extractLsb' (8*j) 8))
        (top-144#64) 16 (fun j => (pair16 r[20] bottom).extractLsb' (8*j) 8) q := by
    intro q hu
    rw [bytes,st.2.2.2.2 q hu,b0_V_5,b0_V_2,b0_V_1,baseOf_sp,baseOf_sp,
      storeData_64_onGpr _ 29#5 (by decide),storeData_64_onGpr _ 30#5 (by decide),
      show LoadStore.StrImmU.dsz ⟨1, 2, 31, 21⟩ = 64 by decide, storeData_64_onGpr _ 21#5 (by decide),storeData_64_onGpr _ 20#5 (by decide),
      storeData_64_onGpr _ 19#5 (by decide),stpLE_eq_pair16,stpLE_eq_pair16]
    have e (j : Nat) (hj : j < 31) (ne : j ≠ 21) (ne' : j ≠ 29) :
        (b0_g_4 base r sp none v)[j] = r[j] := by
      rw [b0_g_4,getElem_setIfInBounds_ne _ hj (by change 21 ≠ j; omega),
        b0_g_3,getElem_setIfInBounds_ne _ hj (by omega)]
    simp only [r,sp,v] at e
    rw [e (20#5).toNat (by decide) (by decide) (by decide),e (19#5).toNat (by decide) (by decide) (by decide)]
    simp only [show (19#5).toNat = 19 by decide,show (30#5).toNat = 30 by decide,
      show (21#5).toNat = 21 by decide,h.out,lr,h.ptr]
    simp only [b0_sp_1,
      show top-128#64 + LoadStore.StpPre.offset ⟨1,122,30,31,29⟩ = top-176#64 by decide +kernel,
      show top-176#64 + LoadStore.StrImmU.offset ⟨1,2,31,21⟩ = top-160#64 by decide +kernel,
      show top-176#64 + LoadStore.StpOffset.offset ⟨1,4,19,31,20⟩ = top-144#64 by decide +kernel]
    rfl
  obtain ⟨lo,old⟩ := h.saved
  have ps : SpanAt scope (top-48#64) 16 8 := stackSpan 4048 16 (by decide) (by decide)
  refine k t ⟨l,st.2.2.1,?_,?_,?_,⟨lo,?_,fun j hj => l.normal _ (ps.covers j hj),ps.low⟩,
    ⟨r[29],?_,fun j hj => l.normal _ (p0.covers j hj),p0.low⟩,
    ⟨?_,fun j hj => l.normal _ (p1.covers j hj),p1.low⟩,
    ⟨r[20],?_,fun j hj => l.normal _ (p4.covers j hj),p4.low⟩⟩ r0 r1 pc.1
  · rw [g,b0_g_7,getElem_setIfInBounds_ne _ (by decide) (by decide),b0_g_6,
      getElem_setIfInBounds_ne _ (by decide) (by decide),b0_g_4,
      getElem_setIfInBounds_eq' _ (by decide) (by decide),mov_orr_val _ 0 21 (by decide)]
    change (b0_g_3 _ _ _ _ _)[0] = _
    rw [b0_g_3,getElem_setIfInBounds_ne _ (by decide) (by decide),d]
  · rw [g,b0_g_7,getElem_setIfInBounds_eq' _ (by decide) (by decide),mov_orr_val _ 1 20 (by decide)]
    change (b0_g_6 _ _ _ _ _)[1] = _
    rw [b0_g_6,b0_g_4,b0_g_3]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact x
  · rw [g,b0_g_7,b0_g_6,b0_g_4,b0_g_3]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h.count
  · intro j hj
    rw [m _ (low (ps.covers j hj)),patch_outside (avoid hj ps.low p4.low (by decide +kernel)),
      patch_outside (avoid hj ps.low p1.low (by decide +kernel)),
      patch_outside (avoid hj ps.low p0.low (by decide +kernel))]
    exact old.bytes j hj
  · intro j hj
    rw [m _ (low (p0.covers j hj)),patch_outside (avoid hj p0.low p4.low (by decide +kernel)),
      patch_outside (avoid hj p0.low p1.low (by decide +kernel)),patch_inside hj (by decide)]
  · intro j hj
    rw [m _ (low (p1.covers j hj)),patch_outside (avoid hj p1.low p4.low (by decide +kernel)),
      patch_inside hj (by decide)]
  · intro j hj
    rw [m _ (low (p4.covers j hj)),patch_inside hj (by decide)]
end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
