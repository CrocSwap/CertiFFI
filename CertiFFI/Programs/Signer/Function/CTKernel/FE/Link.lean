/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Norm
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Cmov
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Add
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Sub
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Mul
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.IsZero
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.FromBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.ToBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Sqr
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Neg
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.SqrN
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Inv

/-! End-to-end intra-FE call-graph composition (D2988): composes all pre-`ret` FE contracts
through `CalleeFrame.compose_ret` and discharges every internal FE call site:
* `ct_fe_norm` (0B) → `ct_fe_add` (16B), `ct_fe_sub` (16B), `ct_fe_mul` (64B),
  `ct_fe_is_zero` (48B), `ct_fe_from_bytes` (16B), `ct_fe_to_bytes` (64B)
* `ct_fe_mul` (64B) → `ct_fe_sqr` (80B = 16B + 64B)
* `ct_fe_sub` (16B) → `ct_fe_neg` (64B = 48B + 16B)
* `ct_fe_sqr` (80B) → `ct_fe_sqr_n` (144B = 64B + 80B)
* `ct_fe_sqr`, `ct_fe_sqr_n`, `ct_fe_mul` → `ct_fe_inv` (368B = 224B + 144B, all 30 call sites)

The linked contracts have no abstract callee-contract hypotheses. For Add, Sub and Mul,
the generated block predicate covers the body but leaves the final word unspecified.
Their code premises therefore include the RET word. Callers that use these blocks
frame untagged addresses, matching the generated memory view. -/

open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot TagEq Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open CertiFFI.Math.PseudoMersenne256
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open Sail ArmFull
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-! ### 0. Shared frame, alignment, and disjointness helpers -/

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

private theorem low_offset {va : BitVec 64} {n j : Nat} (h : va.toNat + n ≤ 2 ^ 55) (hj : j < n) :
    Untagged (va + BitVec.ofNat 64 j) := by
  apply CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem feMemAt_of_ret {s t : State} {ptr : BitVec 64} {x : Limbs4}
    (hlow : ptr.toNat + 32 ≤ 2 ^ 55)
    (hrp : RetPost s t IsaWitness.Release.Export.Walk.CalleeFrame.retX30Fields)
    (h : FeMemAt s ptr x) : FeMemAt t ptr x :=
  ⟨word64At_frame_of_noWrite (fun q _ => hrp.frame q) (by omega) h.1,
   word64At_frame_of_noWrite (fun q _ => hrp.frame q) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.1,
   word64At_frame_of_noWrite (fun q _ => hrp.frame q) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.2.1,
   word64At_frame_of_noWrite (fun q _ => hrp.frame q) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) h.2.2.2⟩

private theorem word64At_of_memEq {s t : State} {va v : BitVec 64}
    (hfr : ∀ j < 8, el0ReadByte? t (va + BitVec.ofNat 64 j) = el0ReadByte? s (va + BitVec.ofNat 64 j))
    (hw : Word64At s va v) : Word64At t va v :=
  hw.mono fun j hj => by rw [hfr j hj]

private theorem feMemAt_of_memEq {s t : State} {ptr : BitVec 64} {x : Limbs4}
    (hfr : ∀ j < 32, el0ReadByte? t (ptr + BitVec.ofNat 64 j) = el0ReadByte? s (ptr + BitVec.ofNat 64 j))
    (h : FeMemAt s ptr x) : FeMemAt t ptr x :=
  ⟨h.1.mono fun j hj => by rw [hfr j (by omega)],
   h.2.1.mono fun j hj => by
     have heq : ptr + 8#64 + BitVec.ofNat 64 j = ptr + BitVec.ofNat 64 (8 + j) := by
       simp only [BitVec.add_assoc, BitVec.ofNat_add]
     rw [heq, hfr (8 + j) (by omega), ← heq],
   h.2.2.1.mono fun j hj => by
     have heq : ptr + 16#64 + BitVec.ofNat 64 j = ptr + BitVec.ofNat 64 (16 + j) := by
       simp only [BitVec.add_assoc, BitVec.ofNat_add]
     rw [heq, hfr (16 + j) (by omega), ← heq],
   h.2.2.2.mono fun j hj => by
     have heq : ptr + 24#64 + BitVec.ofNat 64 j = ptr + BitVec.ofNat 64 (24 + j) := by
       simp only [BitVec.add_assoc, BitVec.ofNat_add]
     rw [heq, hfr (24 + j) (by omega), ← heq]⟩

private theorem feCanonical_zero : FeCanonical Limbs4.zero := by
  unfold FeCanonical Canonical; decide +kernel

private theorem not_inFoot_of_symm {a b : BitVec 64} {m n : Nat}
    (haLow : a.toNat + m ≤ 2 ^ 55) (hbLow : b.toNat + n ≤ 2 ^ 55)
    (hdisj : ∀ j < m, ¬ InFoot b n (a + BitVec.ofNat 64 j)) :
    ∀ i < n, ¬ InFoot a m (b + BitVec.ofNat 64 i) := by
  intro i hi ⟨j, hj, heq⟩
  apply hdisj j hj
  refine ⟨i, hi, ?_⟩
  have h1 : (b + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 : (a + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn := tagEq_low_toNat h1 h2 heq
  unfold TagEq
  rw [untag_eq_self_of_lt h2, untag_eq_self_of_lt h1]
  exact BitVec.eq_of_toNat_eq hn.symm

private theorem inFoot_disj_slots {base : BitVec 64} {size off1 n1 off2 n2 : Nat}
    (hlow : base.toNat + size ≤ 2 ^ 55) (h1 : off1 + n1 ≤ size) (h2 : off2 + n2 ≤ size)
    (hsep : off1 + n1 ≤ off2 ∨ off2 + n2 ≤ off1) :
    ∀ j < n1, ¬ InFoot (base + BitVec.ofNat 64 off2) n2 (base + BitVec.ofNat 64 off1 + BitVec.ofNat 64 j) := by
  intro j hj ⟨i, hi, heq⟩
  have hL : (base + BitVec.ofNat 64 off1 + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hR : (base + BitVec.ofNat 64 off2 + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn := tagEq_low_toNat hL hR heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn
  omega

private theorem add_ofNat_assoc (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### 1. Call-to-LR contract for `ct_fe_norm` (0B stack) -/

/-- Full call-to-LR contract for `ct_fe_norm` (including `RET X30`). -/
theorem ct_fe_norm_ret_contract
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (baseNorm retPC : BitVec 64)
    (hcode : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (rPtr : BitVec 64) (r : Limbs4) (s₀ : State)
    (hlr0 : s₀.regs.gpr[30] = retPC) :
    Contract E (Gen.CtFeNormWalk.pcAt baseNorm 0) retPC
      (fun s => NormBase E rPtr s₀ s ∧ FeMemAt s rPtr r)
      (fun t => NormBase E rPtr s₀ t ∧ FeMemAt t rPtr (feNorm r)) := by
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeNormWalk.pcAt baseNorm (Gen.CtFeNorm.count - 1)) retPC :=
    ⟨by rw [← show Gen.CtFeNorm.words 26 = CalleeFrame.retX30Word by decide +kernel]; exact hcode 26 (by decide), hretMem, hretLow⟩
  refine CalleeFrame.compose_ret good hdet
    (ct_fe_norm_contract E good hdet baseNorm hcode rPtr r s₀)
    hretSite
    (fun s ⟨hb, _⟩ => (hb.callee 30 (by decide) (by decide)).trans hlr0)
    (fun s t ⟨hb, hfe⟩ hrp hw => ⟨
      { x0 := hrp.gpr.symm ▸ hb.x0
        sp := hrp.sp.trans hb.sp
        callee := fun reg hreg h19 => hrp.gpr.symm ▸ hb.callee reg hreg h19
        rRead := hb.rRead.carry hw
        rWrite := hb.rWrite.carry hw
        memFrame := fun q hlo hnot => by
          rw [hrp.frame q, el0ReadByte_seeReset, hb.memFrame q hlo hnot] },
      feMemAt_of_ret hb.rWrite.low hrp hfe⟩)

/-- Full call-to-LR contract for `ct_fe_cmov` (including `RET X30`). -/
theorem ct_fe_cmov_ret_contract
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (baseCmov retPC : BitVec 64)
    (hcode : ∀ i < Gen.CtFeCmov.count, E.code (Gen.CtFeCmovWalk.pcAt baseCmov i) (Gen.CtFeCmov.words i))
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (rPtr aPtr flag : BitVec 64) (r a : Limbs4) (s₀ : State)
    (halias : rPtr = aPtr ∨ Disjoint32 rPtr aPtr)
    (hlr0 : s₀.regs.gpr[30] = retPC) :
    Contract E (Gen.CtFeCmovWalk.pcAt baseCmov 0) retPC
      (fun s => CmovBase E rPtr aPtr s₀ s ∧ s.regs.gpr[2] = flag ∧ FeMemAt s rPtr r ∧ FeMemAt s aPtr a)
      (fun t => CmovBase E rPtr aPtr s₀ t ∧ FeMemAt t rPtr (if flag &&& 1#64 = 0#64 then r else a)) := by
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeCmovWalk.pcAt baseCmov (Gen.CtFeCmov.count - 1)) retPC :=
    ⟨by rw [← show Gen.CtFeCmov.words 25 = CalleeFrame.retX30Word by decide +kernel]; exact hcode 25 (by decide), hretMem, hretLow⟩
  refine CalleeFrame.compose_ret good hdet
    (ct_fe_cmov_contract E good hdet baseCmov hcode rPtr aPtr flag r a s₀ halias)
    hretSite
    (fun s ⟨hb, _⟩ => (hb.callee 30 (by decide) (by decide)).trans hlr0)
    (fun s t ⟨hb, hfe⟩ hrp hw => ⟨
      { x0 := hrp.gpr.symm ▸ hb.x0
        x1 := hrp.gpr.symm ▸ hb.x1
        sp := hrp.sp.trans hb.sp
        callee := fun reg hreg h19 => hrp.gpr.symm ▸ hb.callee reg hreg h19
        aRead := hb.aRead.carry hw
        rRead := hb.rRead.carry hw
        rWrite := hb.rWrite.carry hw
        memFrame := fun q hlo hnot => by
          rw [hrp.frame q, el0ReadByte_seeReset, hb.memFrame q hlo hnot] },
      feMemAt_of_ret hb.rWrite.low hrp hfe⟩)

/-! ### 2. Depth-1 linked contracts (`Add`, `Sub`, `Mul`, `IsZero`, `FromBytes`, `ToBytes`) -/

/-- Discharged `AddNormCalleeContract` from `ct_fe_norm_ret_contract`. -/
theorem addNorm_of_norm
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (baseNorm retPC rPtr sp1 : BitVec 64)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (x : Limbs4) (s₀ : State)
    (hdisjRS : ∀ j < 16, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    AddNormCalleeContract E (Gen.CtFeNormWalk.pcAt baseNorm 0) retPC rPtr sp1 x s₀ := by
  intro u hAtU ⟨hx0, hlr, hsp, hcal, hw29, hw30, hstk, hrR, hrW, hfe, hmem⟩
  have hnorm := ct_fe_norm_ret_contract E good hdet baseNorm retPC hcodeNorm hretMem hretLow rPtr x u hlr
  have hpre : NormBase E rPtr u u ∧ FeMemAt u rPtr x :=
    ⟨⟨hx0, rfl, fun _ _ _ => rfl, hrR, hrW, fun _ _ _ => rfl⟩, hfe⟩
  obtain ⟨n, t, hrun, hAtT, hbT, hfeT⟩ := hnorm u hAtU hpre
  have hlow16 := hstk.low
  refine ⟨n, t, hrun, hAtT, hbT.sp.trans hsp,
    fun reg hreg h19 h29 => (hbT.callee reg hreg h19).trans (hcal reg hreg h19 h29),
    word64At_of_memEq (fun j hj => hbT.memFrame _ (low_getLsbD55 hlow16 (by omega)) (hdisjRS j (by omega))) hw29,
    word64At_of_memEq (fun j hj => by
      rw [add_ofNat_assoc sp1 8 j]
      exact hbT.memFrame _ (low_getLsbD55 hlow16 (by omega)) (hdisjRS (8 + j) (by omega))) hw30,
    hstk.carry hrun.walk, hbT.rRead, hbT.rWrite, hfeT,
    fun q hlo hnotR hnotS => (hbT.memFrame q hlo.low hnotR).trans (hmem q hlo hnotR hnotS)⟩

theorem ct_fe_add_linked_body
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseAdd baseNorm rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (blWord : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hcodeAdd : Gen.CtFeAddBlocks.CodeAt E baseAdd ∧
      E.code (Gen.CtFeAddBlocks.pcAt baseAdd (Gen.CtFeAdd.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hbl : CalleeFrame.BlSite E (Gen.CtFeAddBlocks.pcAt baseAdd 21) (Gen.CtFeNormWalk.pcAt baseNorm 0) blWord blImm)
    (hret22Low : (Gen.CtFeAddBlocks.pcAt baseAdd 22).toNat < 2 ^ 55)
    (hdisjRS : ∀ j < 16, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeAddBlocks.pcAt baseAdd 0) (Gen.CtFeAddBlocks.pcAt baseAdd (Gen.CtFeAdd.count - 1))
      (AddEntry E rPtr aPtr bPtr sp1 a b s₀)
      (AddExit E rPtr sp1 a b s₀) := by
  have hret22Mem : ∃ rw, E.code (Gen.CtFeAddBlocks.pcAt baseAdd 22) rw :=
    hcodeAdd.1.2 22 (by decide)
  have hbody := ct_fe_add_contract E good hdet baseAdd (Gen.CtFeNormWalk.pcAt baseNorm 0)
    rPtr aPtr bPtr sp1 a b blWord blImm s₀ hcodeAdd.1 hbl
    (addNorm_of_norm E good hdet baseNorm (Gen.CtFeAddBlocks.pcAt baseAdd 22) rPtr sp1
      hcodeNorm hret22Mem hret22Low _ s₀ hdisjRS)
  exact hbody

/-- End-to-end call-to-LR contract for `ct_fe_add` with `ct_fe_norm` discharged. -/
theorem ct_fe_add_linked
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseAdd baseNorm retPC rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (blWord : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hlr0 : s₀.regs.gpr[30] = retPC)
    (hcodeAdd : Gen.CtFeAddBlocks.CodeAt E baseAdd ∧
      E.code (Gen.CtFeAddBlocks.pcAt baseAdd (Gen.CtFeAdd.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hbl : CalleeFrame.BlSite E (Gen.CtFeAddBlocks.pcAt baseAdd 21) (Gen.CtFeNormWalk.pcAt baseNorm 0) blWord blImm)
    (hret22Low : (Gen.CtFeAddBlocks.pcAt baseAdd 22).toNat < 2 ^ 55)
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (hdisjRS : ∀ j < 16, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeAddBlocks.pcAt baseAdd 0) retPC
      (AddEntry E rPtr aPtr bPtr sp1 a b s₀)
      (AddExit E rPtr sp1 a b s₀) := by
  have hbody := ct_fe_add_linked_body E good hdet baseAdd baseNorm rPtr aPtr bPtr sp1 a b blWord blImm s₀
    hcodeAdd hcodeNorm hbl hret22Low hdisjRS
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeAddBlocks.pcAt baseAdd (Gen.CtFeAdd.count - 1)) retPC :=
    ⟨hcodeAdd.2, hretMem, hretLow⟩
  refine CalleeFrame.compose_ret good hdet hbody hretSite
    (fun s he => (he.callee 30 (by decide) (by decide)).trans hlr0)
    (fun s t he hrp hw =>
      { sp := hrp.sp.trans he.sp
        callee := fun reg hreg h19 => hrp.gpr.symm ▸ he.callee reg hreg h19
        stk := he.stk.carry hw
        rRead := he.rRead.carry hw
        rWrite := he.rWrite.carry hw
        res := feMemAt_of_ret he.rWrite.low hrp he.res
        memFrame := fun q hlo hnotR hnotS => by
          rw [hrp.frame q, el0ReadByte_seeReset, he.memFrame q hlo hnotR hnotS] })

/-- Discharged `SubNormCalleeContract` from `ct_fe_norm_ret_contract`. -/
theorem subNorm_of_norm
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (baseNorm retPC rPtr sp1 : BitVec 64)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (u : Limbs4) (s₀ : State)
    (hdisjRS : ∀ j < 16, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    SubNormCalleeContract E (Gen.CtFeNormWalk.pcAt baseNorm 0) retPC rPtr sp1 u s₀ :=
  addNorm_of_norm E good hdet baseNorm retPC rPtr sp1 hcodeNorm hretMem hretLow u s₀ hdisjRS

theorem ct_fe_sub_linked_body
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseSub baseNorm rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (blWord : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hcodeSub : Gen.CtFeSubBlocks.CodeAt E baseSub ∧
      E.code (Gen.CtFeSubBlocks.pcAt baseSub (Gen.CtFeSub.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hbl : CalleeFrame.BlSite E (Gen.CtFeSubBlocks.pcAt baseSub 37) (Gen.CtFeNormWalk.pcAt baseNorm 0) blWord blImm)
    (hret38Low : (Gen.CtFeSubBlocks.pcAt baseSub 38).toNat < 2 ^ 55)
    (hdisjRS : ∀ j < 16, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeSubBlocks.pcAt baseSub 0) (Gen.CtFeSubBlocks.pcAt baseSub (Gen.CtFeSub.count - 1))
      (SubEntry E rPtr aPtr bPtr sp1 a b s₀)
      (SubExit E rPtr sp1 a b s₀) := by
  have hret38Mem : ∃ rw, E.code (Gen.CtFeSubBlocks.pcAt baseSub 38) rw :=
    hcodeSub.1.2 38 (by decide)
  exact ct_fe_sub_contract E good hdet baseSub (Gen.CtFeNormWalk.pcAt baseNorm 0)
    rPtr aPtr bPtr sp1 a b blWord blImm s₀ hcodeSub.1 hbl
    (subNorm_of_norm E good hdet baseNorm (Gen.CtFeSubBlocks.pcAt baseSub 38) rPtr sp1
      hcodeNorm hret38Mem hret38Low _ s₀ hdisjRS)

/-- End-to-end call-to-LR contract for `ct_fe_sub` with `ct_fe_norm` discharged. -/
theorem ct_fe_sub_linked
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseSub baseNorm retPC rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (blWord : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hlr0 : s₀.regs.gpr[30] = retPC)
    (hcodeSub : Gen.CtFeSubBlocks.CodeAt E baseSub ∧
      E.code (Gen.CtFeSubBlocks.pcAt baseSub (Gen.CtFeSub.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hbl : CalleeFrame.BlSite E (Gen.CtFeSubBlocks.pcAt baseSub 37) (Gen.CtFeNormWalk.pcAt baseNorm 0) blWord blImm)
    (hret38Low : (Gen.CtFeSubBlocks.pcAt baseSub 38).toNat < 2 ^ 55)
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (hdisjRS : ∀ j < 16, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeSubBlocks.pcAt baseSub 0) retPC
      (SubEntry E rPtr aPtr bPtr sp1 a b s₀)
      (SubExit E rPtr sp1 a b s₀) := by
  have hbody := ct_fe_sub_linked_body E good hdet baseSub baseNorm rPtr aPtr bPtr sp1 a b blWord blImm s₀
    hcodeSub hcodeNorm hbl hret38Low hdisjRS
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeSubBlocks.pcAt baseSub (Gen.CtFeSub.count - 1)) retPC :=
    ⟨hcodeSub.2, hretMem, hretLow⟩
  refine CalleeFrame.compose_ret good hdet hbody hretSite
    (fun s he => (he.callee 30 (by decide) (by decide)).trans hlr0)
    (fun s t he hrp hw =>
      { sp := hrp.sp.trans he.sp
        callee := fun reg hreg h19 => hrp.gpr.symm ▸ he.callee reg hreg h19
        stk := he.stk.carry hw
        rRead := he.rRead.carry hw
        rWrite := he.rWrite.carry hw
        res := feMemAt_of_ret he.rWrite.low hrp he.res
        memFrame := fun q hlo hnotR hnotS => by
          rw [hrp.frame q, el0ReadByte_seeReset, he.memFrame q hlo hnotR hnotS] })

/-- Discharged `MulNormCalleeContract` from `ct_fe_norm_ret_contract`. -/
theorem mulNorm_of_norm
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (baseNorm retPC rPtr sp1 : BitVec 64)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (x : Limbs4) (s₀ : State)
    (hdisjRS : ∀ j < 64, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    MulNormCalleeContract E (Gen.CtFeNormWalk.pcAt baseNorm 0) retPC rPtr sp1 x s₀ := by
  intro u hAtU ⟨hx0, hlr, hsp, hcal, hw29, hw30, hw24, hw23, hw22, hw21, hw20, hw19, hstk, hrR, hrW, hfe, hmem⟩
  have hnorm := ct_fe_norm_ret_contract E good hdet baseNorm retPC hcodeNorm hretMem hretLow rPtr x u hlr
  have hpre : NormBase E rPtr u u ∧ FeMemAt u rPtr x :=
    ⟨⟨hx0, rfl, fun _ _ _ => rfl, hrR, hrW, fun _ _ _ => rfl⟩, hfe⟩
  obtain ⟨n, t, hrun, hAtT, hbT, hfeT⟩ := hnorm u hAtU hpre
  have hlow64 := hstk.low
  have hslot : ∀ off, off + 8 ≤ 64 → ∀ j < 8,
      el0ReadByte? t (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
      el0ReadByte? u (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off hoff j hj
    rw [add_ofNat_assoc sp1 off j]
    exact hbT.memFrame _ (low_getLsbD55 hlow64 (by omega)) (hdisjRS (off + j) (by omega))
  refine ⟨n, t, hrun, hAtT, hbT.sp.trans hsp,
    fun reg hreg h25 h29 => (hbT.callee reg hreg (by omega)).trans (hcal reg hreg h25 h29),
    word64At_of_memEq (fun j hj => hbT.memFrame _ (low_getLsbD55 hlow64 (by omega)) (hdisjRS j (by omega))) hw29,
    word64At_of_memEq (hslot 8 (by decide)) hw30,
    word64At_of_memEq (hslot 16 (by decide)) hw24,
    word64At_of_memEq (hslot 24 (by decide)) hw23,
    word64At_of_memEq (hslot 32 (by decide)) hw22,
    word64At_of_memEq (hslot 40 (by decide)) hw21,
    word64At_of_memEq (hslot 48 (by decide)) hw20,
    word64At_of_memEq (hslot 56 (by decide)) hw19,
    hstk.carry hrun.walk, hbT.rRead, hbT.rWrite, hfeT,
    fun q hlo hnotR hnotS => (hbT.memFrame q hlo.low hnotR).trans (hmem q hlo hnotR hnotS)⟩

theorem ct_fe_mul_linked_body
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseMul baseNorm rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (blWord : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hcodeMul : Gen.CtFeMulBlocks.CodeAt E baseMul ∧
      E.code (Gen.CtFeMulBlocks.pcAt baseMul (Gen.CtFeMul.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hbl : CalleeFrame.BlSite E (Gen.CtFeMulBlocks.pcAt baseMul 126) (Gen.CtFeNormWalk.pcAt baseNorm 0) blWord blImm)
    (hret127Low : (Gen.CtFeMulBlocks.pcAt baseMul 127).toNat < 2 ^ 55)
    (hdisjRS : ∀ j < 64, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeMulBlocks.pcAt baseMul 0) (Gen.CtFeMulBlocks.pcAt baseMul (Gen.CtFeMul.count - 1))
      (MulEntry E rPtr aPtr bPtr sp1 a b s₀)
      (MulExit E rPtr sp1 a b s₀) := by
  have hret127Mem : ∃ rw, E.code (Gen.CtFeMulBlocks.pcAt baseMul 127) rw :=
    hcodeMul.1.2 127 (by decide)
  have hbody := ct_fe_mul_contract E good hdet baseMul (Gen.CtFeNormWalk.pcAt baseNorm 0)
    rPtr aPtr bPtr sp1 a b blWord blImm s₀ hcodeMul.1 hbl
    (fun x _ => mulNorm_of_norm E good hdet baseNorm (Gen.CtFeMulBlocks.pcAt baseMul 127) rPtr sp1
      hcodeNorm hret127Mem hret127Low x s₀ hdisjRS)
  exact hbody

/-- End-to-end call-to-LR contract for `ct_fe_mul` with `ct_fe_norm` discharged. -/
theorem ct_fe_mul_linked
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseMul baseNorm retPC rPtr aPtr bPtr sp1 : BitVec 64) (a b : Limbs4)
    (blWord : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hlr0 : s₀.regs.gpr[30] = retPC)
    (hcodeMul : Gen.CtFeMulBlocks.CodeAt E baseMul ∧
      E.code (Gen.CtFeMulBlocks.pcAt baseMul (Gen.CtFeMul.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hbl : CalleeFrame.BlSite E (Gen.CtFeMulBlocks.pcAt baseMul 126) (Gen.CtFeNormWalk.pcAt baseNorm 0) blWord blImm)
    (hret127Low : (Gen.CtFeMulBlocks.pcAt baseMul 127).toNat < 2 ^ 55)
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (hdisjRS : ∀ j < 64, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeMulBlocks.pcAt baseMul 0) retPC
      (MulEntry E rPtr aPtr bPtr sp1 a b s₀)
      (MulExit E rPtr sp1 a b s₀) := by
  have hbody := ct_fe_mul_linked_body E good hdet baseMul baseNorm rPtr aPtr bPtr sp1 a b blWord blImm s₀
    hcodeMul hcodeNorm hbl hret127Low hdisjRS
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeMulBlocks.pcAt baseMul (Gen.CtFeMul.count - 1)) retPC :=
    ⟨hcodeMul.2, hretMem, hretLow⟩
  refine CalleeFrame.compose_ret good hdet hbody hretSite
    (fun s he => (he.callee 30 (by decide) (by decide)).trans hlr0)
    (fun s t he hrp hw =>
      { sp := hrp.sp.trans he.sp
        callee := fun reg hreg h19 => hrp.gpr.symm ▸ he.callee reg hreg h19
        stk := he.stk.carry hw
        rRead := he.rRead.carry hw
        rWrite := he.rWrite.carry hw
        res := feMemAt_of_ret he.rWrite.low hrp he.res
        memFrame := fun q hlo hnotR hnotS => by
          rw [hrp.frame q, el0ReadByte_seeReset, he.memFrame q hlo hnotR hnotS] })

theorem ct_fe_is_zero_linked_body
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseIsZ baseNorm aPtr sp1 : BitVec 64) (a : Limbs4)
    (blW : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hcodeIsZ : ∀ i < Gen.CtFeIsZero.count, i ≠ 8 → E.code (Gen.CtFeIsZeroWalk.pcAt baseIsZ i) (Gen.CtFeIsZero.words i))
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hbl : CalleeFrame.BlSite E (Gen.CtFeIsZeroWalk.pcAt baseIsZ 8) (Gen.CtFeNormWalk.pcAt baseNorm 0) blW blImm)
    (hret9Low : (Gen.CtFeIsZeroWalk.pcAt baseIsZ 9).toNat < 2 ^ 55)
    (hdisjA : ∀ j < 32, ¬ InFoot sp1 48 (aPtr + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeIsZeroWalk.pcAt baseIsZ 0) (Gen.CtFeIsZeroWalk.pcAt baseIsZ (Gen.CtFeIsZero.count - 1))
      (fun s => IsZeroState E aPtr sp1 a s₀ s 0)
      (fun t => IsZeroState E aPtr sp1 a s₀ t 18) := by
  have hret9Mem : ∃ rw, E.code (Gen.CtFeIsZeroWalk.pcAt baseIsZ 9) rw :=
    ⟨Gen.CtFeIsZero.words 9, hcodeIsZ 9 (by decide) (by decide)⟩
  have hnormCallee : NormOnStackCalleeContract E (Gen.CtFeNormWalk.pcAt baseNorm 0) (Gen.CtFeIsZeroWalk.pcAt baseIsZ 9) sp1 a s₀ := by
    intro u hAtU ⟨hx0, hlr, hsp, hcal, hw29, hw30, hstk, hfe, hmem⟩
    have hnorm := ct_fe_norm_ret_contract E good hdet baseNorm (Gen.CtFeIsZeroWalk.pcAt baseIsZ 9)
      hcodeNorm hret9Mem hret9Low sp1 a u hlr
    have hrR : FeReadAccess u sp1 := by simpa using FeReadAccess.of_stackBudget hstk 0 (by decide)
    have hrW : FeWriteAccess E u sp1 := by simpa using FeWriteAccess.of_stackBudget hstk 0 (by decide)
    obtain ⟨n, t, hrun, hAtT, hbT, hfeT⟩ := hnorm u hAtU
      ⟨⟨hx0, rfl, fun _ _ _ => rfl, hrR, hrW, fun _ _ _ => rfl⟩, hfe⟩
    have hlow48 := hstk.low
    have hslot : ∀ off, 32 ≤ off → off + 8 ≤ 48 → ∀ j < 8,
        el0ReadByte? t (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        el0ReadByte? u (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro off h32 h48 j hj
      have hdisj := inFoot_disj_slots hlow48 (off1 := off) (n1 := 8) (off2 := 0) (n2 := 32) (by omega) (by decide) (Or.inr h32) j hj
      simp only [BitVec.add_zero] at hdisj
      exact hbT.memFrame _ (by rw [add_ofNat_assoc]; exact low_getLsbD55 hlow48 (by omega)) hdisj
    refine ⟨n, t, hrun, hAtT, hbT.sp.trans hsp,
      fun reg hreg h19 h29 => (hbT.callee reg hreg h19).trans (hcal reg hreg h19 h29),
      word64At_of_memEq (hslot 32 (by decide) (by decide)) hw29,
      word64At_of_memEq (hslot 40 (by decide) (by decide)) hw30,
      hstk.carry hrun.walk, hfeT,
      fun q hlo hnot => (hbT.memFrame q hlo (fun ⟨i, hi, heq⟩ => hnot ⟨i, by omega, heq⟩)).trans (hmem q hlo hnot)⟩
  have hbody := ct_fe_is_zero_contract E good hdet baseIsZ (Gen.CtFeNormWalk.pcAt baseNorm 0) blW blImm
    hcodeIsZ hbl aPtr sp1 a s₀ hdisjA hnormCallee
  exact hbody

/-- End-to-end call-to-LR contract for `ct_fe_is_zero` with `ct_fe_norm` discharged. -/
theorem ct_fe_is_zero_linked
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseIsZ baseNorm retPC aPtr sp1 : BitVec 64) (a : Limbs4)
    (blW : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hlr0 : s₀.regs.gpr[30] = retPC)
    (hcodeIsZ : ∀ i < Gen.CtFeIsZero.count, i ≠ 8 → E.code (Gen.CtFeIsZeroWalk.pcAt baseIsZ i) (Gen.CtFeIsZero.words i))
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hbl : CalleeFrame.BlSite E (Gen.CtFeIsZeroWalk.pcAt baseIsZ 8) (Gen.CtFeNormWalk.pcAt baseNorm 0) blW blImm)
    (hret9Low : (Gen.CtFeIsZeroWalk.pcAt baseIsZ 9).toNat < 2 ^ 55)
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (hdisjA : ∀ j < 32, ¬ InFoot sp1 48 (aPtr + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeIsZeroWalk.pcAt baseIsZ 0) retPC
      (fun s => IsZeroState E aPtr sp1 a s₀ s 0)
      (fun t => IsZeroState E aPtr sp1 a s₀ t 18) := by
  have hbody := ct_fe_is_zero_linked_body E good hdet baseIsZ baseNorm aPtr sp1 a blW blImm s₀ hcodeIsZ
    hcodeNorm hbl hret9Low hdisjA
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeIsZeroWalk.pcAt baseIsZ (Gen.CtFeIsZero.count - 1)) retPC :=
    ⟨by rw [← show Gen.CtFeIsZero.words 18 = CalleeFrame.retX30Word by decide +kernel]; exact hcodeIsZ 18 (by decide) (by decide), hretMem, hretLow⟩
  refine CalleeFrame.compose_ret good hdet hbody hretSite
    (fun s ⟨_, _, hcal, _, _⟩ => (hcal 30 (by decide) (by decide)).trans hlr0)
    (fun s t ⟨hx0, hsp, hcal, hstk, hmem⟩ hrp hw =>
      ⟨hrp.gpr.symm ▸ hx0, hrp.sp.trans hsp,
       fun reg hreg h19 => hrp.gpr.symm ▸ hcal reg hreg h19,
       hstk.carry hw,
       fun q hlo hnot => by rw [hrp.frame q, el0ReadByte_seeReset, hmem q hlo hnot]⟩)

/-- End-to-end call-to-LR contract for `ct_fe_from_bytes` with `ct_fe_norm` discharged. -/
theorem ct_fe_from_bytes_linked
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseFb baseNorm retPC rPtr bPtr sp1 : BitVec 64) (b : Nat → BitVec 8)
    (blW : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hlr0 : s₀.regs.gpr[30] = retPC)
    (hcodeFb : ∀ i < Gen.CtFeFromBytes.count, i ≠ 14 → E.code (Gen.CtFeFromBytesWalk.pcAt baseFb i) (Gen.CtFeFromBytes.words i))
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hbl : CalleeFrame.BlSite E (Gen.CtFeFromBytesWalk.pcAt baseFb 14) (Gen.CtFeNormWalk.pcAt baseNorm 0) blW blImm)
    (hret15Low : (Gen.CtFeFromBytesWalk.pcAt baseFb 15).toNat < 2 ^ 55)
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (hrLow : rPtr.toNat + 32 ≤ 2 ^ 55)
    (hdisjRB : Disjoint32 rPtr bPtr)
    (hdisjBS : ∀ j < 32, ¬ InFoot sp1 16 (bPtr + BitVec.ofNat 64 j))
    (hdisjRS : ∀ j < 32, ¬ InFoot sp1 16 (rPtr + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeFromBytesWalk.pcAt baseFb 0) retPC
      (fun s => FromBytesState E rPtr bPtr sp1 b s₀ s 0)
      (fun t => FromBytesState E rPtr bPtr sp1 b s₀ t 16) := by
  have hret15Mem : ∃ rw, E.code (Gen.CtFeFromBytesWalk.pcAt baseFb 15) rw :=
    ⟨Gen.CtFeFromBytes.words 15, hcodeFb 15 (by decide) (by decide)⟩
  have hnormCallee : NormOnRCalleeContract E (Gen.CtFeNormWalk.pcAt baseNorm 0) (Gen.CtFeFromBytesWalk.pcAt baseFb 15)
      rPtr sp1 (fromBytes4 b) s₀ := by
    intro u hAtU ⟨hx0, hlr, hsp, hcal, hw29, hw30, hstk, hrR, hrW, hfe, hmem⟩
    have hdisjSR := not_inFoot_of_symm hrLow hstk.low hdisjRS
    have hnorm := ct_fe_norm_ret_contract E good hdet baseNorm (Gen.CtFeFromBytesWalk.pcAt baseFb 15) hcodeNorm hret15Mem hret15Low rPtr (fromBytes4 b) u hlr
    have hpre : NormBase E rPtr u u ∧ FeMemAt u rPtr (fromBytes4 b) :=
      ⟨⟨hx0, rfl, fun _ _ _ => rfl, hrR, hrW, fun _ _ _ => rfl⟩, hfe⟩
    obtain ⟨n, t, hrun, hAtT, hbT, hfeT⟩ := hnorm u hAtU hpre
    have hlow16 := hstk.low
    refine ⟨n, t, hrun, hAtT, hbT.sp.trans hsp,
      fun reg hreg h19 h29 => (hbT.callee reg hreg h19).trans (hcal reg hreg h19 h29),
      word64At_of_memEq (fun j hj => hbT.memFrame _ (low_getLsbD55 hlow16 (by omega)) (hdisjSR j (by omega))) hw29,
      word64At_of_memEq (fun j hj => by
        rw [add_ofNat_assoc sp1 8 j]
        exact hbT.memFrame _ (low_getLsbD55 hlow16 (by omega)) (hdisjSR (8 + j) (by omega))) hw30,
      hstk.carry hrun.walk, hbT.rRead, hbT.rWrite, hfeT,
      fun q hlo hnotR hnotS => (hbT.memFrame q hlo hnotR).trans (hmem q hlo hnotR hnotS)⟩
  have hbody := ct_fe_from_bytes_contract E good hdet baseFb (Gen.CtFeNormWalk.pcAt baseNorm 0) blW blImm
    hcodeFb hbl rPtr bPtr sp1 b s₀ hrLow hdisjRB hdisjBS hdisjRS hnormCallee
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeFromBytesWalk.pcAt baseFb (Gen.CtFeFromBytes.count - 1)) retPC :=
    ⟨by rw [← show Gen.CtFeFromBytes.words 16 = CalleeFrame.retX30Word by decide +kernel]; exact hcodeFb 16 (by decide) (by decide), hretMem, hretLow⟩
  refine CalleeFrame.compose_ret good hdet hbody hretSite
    (fun s ⟨_, hcal, _, _, _, _, _⟩ => (hcal 30 (by decide) (by decide)).trans hlr0)
    (fun s t ⟨hsp, hcal, hstk, hrR, hrW, hfe, hmem⟩ hrp hw =>
      ⟨hrp.sp.trans hsp, fun reg hreg h19 => hrp.gpr.symm ▸ hcal reg hreg h19,
       hstk.carry hw, hrR.carry hw, hrW.carry hw, feMemAt_of_ret hrW.low hrp hfe,
       fun q hlo hnotR hnotS => by rw [hrp.frame q, el0ReadByte_seeReset, hmem q hlo hnotR hnotS]⟩)

theorem ct_fe_to_bytes_linked_body
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseTb baseNorm outPtr aPtr sp1 : BitVec 64) (a : Limbs4)
    (blW : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hcodeTb : ∀ i < Gen.CtFeToBytes.count, i ≠ 10 → E.code (Gen.CtFeToBytesWalk.pcAt baseTb i) (Gen.CtFeToBytes.words i))
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hbl : CalleeFrame.BlSite E (Gen.CtFeToBytesWalk.pcAt baseTb 10) (Gen.CtFeNormWalk.pcAt baseNorm 0) blW blImm)
    (hret11Low : (Gen.CtFeToBytesWalk.pcAt baseTb 11).toNat < 2 ^ 55)
    (hdisjAS : ∀ j < 32, ¬ InFoot sp1 64 (aPtr + BitVec.ofNat 64 j))
    (hdisjSO : ∀ j < 64, ¬ InFoot outPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeToBytesWalk.pcAt baseTb 0) (Gen.CtFeToBytesWalk.pcAt baseTb (Gen.CtFeToBytes.count - 1))
      (fun s => ToBytesState E outPtr aPtr sp1 a s₀ s 0)
      (fun t => ToBytesState E outPtr aPtr sp1 a s₀ t 22) := by
  have hret11Mem : ∃ rw, E.code (Gen.CtFeToBytesWalk.pcAt baseTb 11) rw :=
    ⟨Gen.CtFeToBytes.words 11, hcodeTb 11 (by decide) (by decide)⟩
  have hnormCallee : NormOnStack64CalleeContract E (Gen.CtFeNormWalk.pcAt baseNorm 0) (Gen.CtFeToBytesWalk.pcAt baseTb 11)
      sp1 outPtr a s₀ := by
    intro u hAtU ⟨hx0, hx19, hlr, hsp, hcal, hfp, hlrM, hx19m, hstk, hoW, hfe, hmem⟩
    have hnorm := ct_fe_norm_ret_contract E good hdet baseNorm (Gen.CtFeToBytesWalk.pcAt baseTb 11)
      hcodeNorm hret11Mem hret11Low sp1 a u hlr
    have hrR : FeReadAccess u sp1 := by simpa using FeReadAccess.of_stackBudget hstk.budget 0 (by decide)
    have hrW : FeWriteAccess E u sp1 := by simpa using FeWriteAccess.of_stackBudget hstk.budget 0 (by decide)
    obtain ⟨n, t, hrun, hAtT, hbT, hfeT⟩ := hnorm u hAtU
      ⟨⟨hx0, rfl, fun _ _ _ => rfl, hrR, hrW, fun _ _ _ => rfl⟩, hfe⟩
    have hlow64 := hstk.budget.low
    have hslot : ∀ off, 32 ≤ off → off + 8 ≤ 64 → ∀ j < 8,
        el0ReadByte? t (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        el0ReadByte? u (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro off h32 h64 j hj
      have hdisj := inFoot_disj_slots hlow64 (off1 := off) (n1 := 8) (off2 := 0) (n2 := 32) (by omega) (by decide) (Or.inr h32) j hj
      simp only [BitVec.add_zero] at hdisj
      exact hbT.memFrame _ (by rw [add_ofNat_assoc]; exact low_getLsbD55 hlow64 (by omega)) hdisj
    refine ⟨n, t, hrun, hAtT, (hbT.callee 19 (by decide) (by decide)).trans hx19, hbT.sp.trans hsp,
      fun reg hreg h20 h29 => (hbT.callee reg hreg (by omega)).trans (hcal reg hreg h20 h29),
      word64At_of_memEq (hslot 32 (by decide) (by decide)) hfp,
      word64At_of_memEq (hslot 40 (by decide) (by decide)) hlrM,
      word64At_of_memEq (hslot 48 (by decide) (by decide)) hx19m,
      hstk.carry hrun.walk, hoW.carry hrun.walk, hfeT,
      fun q hlo hnot => (hbT.memFrame q hlo (fun ⟨i, hi, heq⟩ => hnot ⟨i, by omega, heq⟩)).trans (hmem q hlo hnot)⟩
  exact ct_fe_to_bytes_contract E good hdet baseTb (Gen.CtFeNormWalk.pcAt baseNorm 0) blW blImm
    hcodeTb hbl outPtr aPtr sp1 a s₀ hdisjAS hdisjSO hnormCallee

/-- End-to-end call-to-LR contract for `ct_fe_to_bytes` with `ct_fe_norm` discharged. -/
theorem ct_fe_to_bytes_linked
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseTb baseNorm retPC outPtr aPtr sp1 : BitVec 64) (a : Limbs4)
    (blW : BitVec 32) (blImm : BitVec 26) (s₀ : State)
    (hlr0 : s₀.regs.gpr[30] = retPC)
    (hcodeTb : ∀ i < Gen.CtFeToBytes.count, i ≠ 10 → E.code (Gen.CtFeToBytesWalk.pcAt baseTb i) (Gen.CtFeToBytes.words i))
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hbl : CalleeFrame.BlSite E (Gen.CtFeToBytesWalk.pcAt baseTb 10) (Gen.CtFeNormWalk.pcAt baseNorm 0) blW blImm)
    (hret11Low : (Gen.CtFeToBytesWalk.pcAt baseTb 11).toNat < 2 ^ 55)
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (hdisjAS : ∀ j < 32, ¬ InFoot sp1 64 (aPtr + BitVec.ofNat 64 j))
    (hdisjSO : ∀ j < 64, ¬ InFoot outPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeToBytesWalk.pcAt baseTb 0) retPC
      (fun s => ToBytesState E outPtr aPtr sp1 a s₀ s 0)
      (fun t => ToBytesState E outPtr aPtr sp1 a s₀ t 22) := by
  have hbody := ct_fe_to_bytes_linked_body E good hdet baseTb baseNorm outPtr aPtr sp1 a blW blImm s₀
    hcodeTb hcodeNorm hbl hret11Low hdisjAS hdisjSO
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeToBytesWalk.pcAt baseTb (Gen.CtFeToBytes.count - 1)) retPC :=
    ⟨by rw [← show Gen.CtFeToBytes.words 22 = CalleeFrame.retX30Word by decide +kernel]; exact hcodeTb 22 (by decide) (by decide), hretMem, hretLow⟩
  refine CalleeFrame.compose_ret good hdet hbody hretSite
    (fun s ⟨_, hcal, _, _, _, _⟩ => (hcal 30 (by decide) (by decide)).trans hlr0)
    (fun s t ⟨hsp, hcal, hbytes, hstk, hoW, hmem⟩ hrp hw =>
      ⟨hrp.sp.trans hsp, fun reg hreg h19 => hrp.gpr.symm ▸ hcal reg hreg h19,
       hbytes.mono (fun j hj => by rw [hrp.frame _, el0ReadByte_seeReset]),
       hstk.carry hw, hoW.carry hw,
       fun q hlo hnotO hnotS => by rw [hrp.frame q, el0ReadByte_seeReset, hmem q hlo hnotO hnotS]⟩)

/-! ### 3. Depth-2 linked contracts (`Sqr` → `Mul` → `Norm`, `Neg` → `Sub` → `Norm`) -/

theorem ct_fe_sqr_linked_body
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseSqr baseMul baseNorm rPtr aPtr sp1 : BitVec 64) (a : Limbs4)
    (blSqrW : BitVec 32) (blSqrImm : BitVec 26)
    (blMulW : BitVec 32) (blMulImm : BitVec 26) (s₀ : State)
    (hcodeSqr : ∀ i < Gen.CtFeSqr.count, i ≠ 3 → E.code (Gen.CtFeSqrWalk.pcAt baseSqr i) (Gen.CtFeSqr.words i))
    (hcodeMul : Gen.CtFeMulBlocks.CodeAt E baseMul ∧
      E.code (Gen.CtFeMulBlocks.pcAt baseMul (Gen.CtFeMul.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hblSqr : CalleeFrame.BlSite E (Gen.CtFeSqrWalk.pcAt baseSqr 3) (Gen.CtFeMulBlocks.pcAt baseMul 0) blSqrW blSqrImm)
    (hblMul : CalleeFrame.BlSite E (Gen.CtFeMulBlocks.pcAt baseMul 126) (Gen.CtFeNormWalk.pcAt baseNorm 0) blMulW blMulImm)
    (hretSqr4Low : (Gen.CtFeSqrWalk.pcAt baseSqr 4).toNat < 2 ^ 55)
    (hretMul127Low : (Gen.CtFeMulBlocks.pcAt baseMul 127).toNat < 2 ^ 55)
    (hdisjA : ∀ j < 32, ¬ InFoot (sp1 - 64#64) 80 (aPtr + BitVec.ofNat 64 j))
    (hdisjR : ∀ j < 80, ¬ InFoot rPtr 32 (sp1 - 64#64 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeSqrWalk.pcAt baseSqr 0) (Gen.CtFeSqrWalk.pcAt baseSqr (Gen.CtFeSqr.count - 1))
      (fun s => SqrState E rPtr aPtr sp1 a s₀ s 0)
      (fun t => SqrState E rPtr aPtr sp1 a s₀ t 5) := by
  have hret4Mem : ∃ rw, E.code (Gen.CtFeSqrWalk.pcAt baseSqr 4) rw :=
    ⟨Gen.CtFeSqr.words 4, hcodeSqr 4 (by decide) (by decide)⟩
  have hdisjRS64 : ∀ j < 64, ¬ InFoot rPtr 32 (sp1 - 64#64 + BitVec.ofNat 64 j) :=
    fun j hj => hdisjR j (by omega)
  have hmulCallee : MulCalleeContract E (Gen.CtFeMulBlocks.pcAt baseMul 0) (Gen.CtFeSqrWalk.pcAt baseSqr 4)
      rPtr aPtr sp1 a s₀ := by
    intro u hAtU ⟨hx0, hx1, hx2, hlr, hsp, hcal, hw29, hw30, hstk, haR, hrR, hrW, hfe, hmem⟩
    have hmul := ct_fe_mul_linked E good hdet baseMul baseNorm (Gen.CtFeSqrWalk.pcAt baseSqr 4)
      rPtr aPtr aPtr (sp1 - 64#64) a a blMulW blMulImm u hlr
      hcodeMul hcodeNorm hblMul hretMul127Low hret4Mem hretSqr4Low hdisjRS64
    have hspMul : u.regs.SP_EL0 = sp1 - 64#64 + 64#64 := by rw [hsp]; bv_omega
    have hcalStk : CalleeFrame.StackBudget E u (sp1 - 64#64) 64 :=
      hstk.callee (calleeDepth := 64) (ownFrame := 16) (subDepth := 64) (by decide) (by decide)
    have hdisjA64 : ∀ j < 32, ¬ InFoot (sp1 - 64#64) 64 (aPtr + BitVec.ofNat 64 j) :=
      fun j hj => CalleeFrame.outside_disj_callee (calleeDepth := 64) (ownFrame := 16) (subDepth := 64) (by decide) (hdisjA j hj)
    have hent : MulEntry E rPtr aPtr aPtr (sp1 - 64#64) a a u u :=
      ⟨rfl, hx0, hx1, hx2, hspMul, hcalStk, haR, haR, hrR, hrW, hfe, hfe, hdisjA64, hdisjA64, hdisjRS64⟩
    obtain ⟨n, t, hrun, hAtT, hex⟩ := hmul u hAtU hent
    have hown := hstk.own (calleeDepth := 64) (ownFrame := 16) (by decide)
    have hdisjROwn : ∀ j < 16, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j) := by
      intro j hj
      have heq : sp1 + BitVec.ofNat 64 j = sp1 - 64#64 + BitVec.ofNat 64 (64 + j) := by
        have h1 : sp1 = sp1 - 64#64 + 64#64 := by bv_omega
        conv => lhs; rw [h1]
        exact add_ofNat_assoc (sp1 - 64#64) 64 j
      rw [heq]; exact hdisjR (64 + j) (by omega)
    refine ⟨n, t, hrun, hAtT,
      by rw [hex.sp]; bv_omega,
      fun reg hreg h19 h29 => (hex.callee reg hreg h19).trans (hcal reg hreg h19 h29),
      word64At_of_memEq (fun j hj => hex.memFrame _ (low_offset hown.low (by omega)) (hdisjROwn j (by omega))
        (CalleeFrame.own_disj_callee (calleeDepth := 64) (ownFrame := 16) (subDepth := 64) hstk (by decide) (by omega))) hw29,
      word64At_of_memEq (fun j hj => by
        rw [add_ofNat_assoc sp1 8 j]
        exact hex.memFrame _ (low_offset hown.low (by omega)) (hdisjROwn (8 + j) (by omega))
          (CalleeFrame.own_disj_callee (calleeDepth := 64) (ownFrame := 16) (subDepth := 64) hstk (by decide) (by omega))) hw30,
      hstk.carry hrun.walk, hex.rRead, hex.rWrite, hex.res,
      fun q hlo hnotR hnotS =>
        (hex.memFrame q hlo hnotR (CalleeFrame.outside_disj_callee (calleeDepth := 64) (ownFrame := 16) (subDepth := 64) (by decide) hnotS)).trans
          (hmem q hlo hnotR hnotS)⟩
  have hbody := ct_fe_sqr_contract E good hdet baseSqr (Gen.CtFeMulBlocks.pcAt baseMul 0) blSqrW blSqrImm
    hcodeSqr hblSqr rPtr aPtr sp1 a s₀ hdisjA hmulCallee
  exact hbody

/-- End-to-end call-to-LR contract for `ct_fe_sqr` (80B = 16B own + 64B `ct_fe_mul`) with
`ct_fe_mul` and `ct_fe_norm` discharged. -/
theorem ct_fe_sqr_linked
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseSqr baseMul baseNorm retPC rPtr aPtr sp1 : BitVec 64) (a : Limbs4)
    (blSqrW : BitVec 32) (blSqrImm : BitVec 26)
    (blMulW : BitVec 32) (blMulImm : BitVec 26) (s₀ : State)
    (hlr0 : s₀.regs.gpr[30] = retPC)
    (hcodeSqr : ∀ i < Gen.CtFeSqr.count, i ≠ 3 → E.code (Gen.CtFeSqrWalk.pcAt baseSqr i) (Gen.CtFeSqr.words i))
    (hcodeMul : Gen.CtFeMulBlocks.CodeAt E baseMul ∧
      E.code (Gen.CtFeMulBlocks.pcAt baseMul (Gen.CtFeMul.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hblSqr : CalleeFrame.BlSite E (Gen.CtFeSqrWalk.pcAt baseSqr 3) (Gen.CtFeMulBlocks.pcAt baseMul 0) blSqrW blSqrImm)
    (hblMul : CalleeFrame.BlSite E (Gen.CtFeMulBlocks.pcAt baseMul 126) (Gen.CtFeNormWalk.pcAt baseNorm 0) blMulW blMulImm)
    (hretSqr4Low : (Gen.CtFeSqrWalk.pcAt baseSqr 4).toNat < 2 ^ 55)
    (hretMul127Low : (Gen.CtFeMulBlocks.pcAt baseMul 127).toNat < 2 ^ 55)
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (hdisjA : ∀ j < 32, ¬ InFoot (sp1 - 64#64) 80 (aPtr + BitVec.ofNat 64 j))
    (hdisjR : ∀ j < 80, ¬ InFoot rPtr 32 (sp1 - 64#64 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeSqrWalk.pcAt baseSqr 0) retPC
      (fun s => SqrState E rPtr aPtr sp1 a s₀ s 0)
      (fun t => SqrState E rPtr aPtr sp1 a s₀ t 5) := by
  have hbody := ct_fe_sqr_linked_body E good hdet baseSqr baseMul baseNorm rPtr aPtr sp1 a blSqrW blSqrImm
    blMulW blMulImm s₀ hcodeSqr hcodeMul hcodeNorm hblSqr hblMul hretSqr4Low hretMul127Low hdisjA hdisjR
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeSqrWalk.pcAt baseSqr (Gen.CtFeSqr.count - 1)) retPC :=
    ⟨by rw [← show Gen.CtFeSqr.words 5 = CalleeFrame.retX30Word by decide +kernel]; exact hcodeSqr 5 (by decide) (by decide), hretMem, hretLow⟩
  refine CalleeFrame.compose_ret good hdet hbody hretSite
    (fun s ⟨_, hcal, _, _, _, _, _⟩ => (hcal 30 (by decide) (by decide)).trans hlr0)
    (fun s t ⟨hsp, hcal, hstk, hrR, hrW, hfe, hmem⟩ hrp hw =>
      ⟨hrp.sp.trans hsp, fun reg hreg h19 => hrp.gpr.symm ▸ hcal reg hreg h19,
       hstk.carry hw, hrR.carry hw, hrW.carry hw, feMemAt_of_ret hrW.low hrp hfe,
       fun q hlo hnotR hnotS => by rw [hrp.frame q, el0ReadByte_seeReset, hmem q hlo hnotR hnotS]⟩)

/-- End-to-end call-to-LR contract for `ct_fe_neg` (64B = 48B own + 16B `ct_fe_sub`) with
`ct_fe_sub` and `ct_fe_norm` discharged. -/
theorem ct_fe_neg_linked
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseNeg baseSub baseNorm retPC rPtr aPtr sp1 : BitVec 64) (a : Limbs4)
    (blNegW : BitVec 32) (blNegImm : BitVec 26)
    (blSubW : BitVec 32) (blSubImm : BitVec 26) (s₀ : State)
    (hlr0 : s₀.regs.gpr[30] = retPC)
    (haCan : FeCanonical a)
    (hcodeNeg : ∀ i < Gen.CtFeNeg.count, i ≠ 7 → E.code (Gen.CtFeNegWalk.pcAt baseNeg i) (Gen.CtFeNeg.words i))
    (hcodeSub : Gen.CtFeSubBlocks.CodeAt E baseSub ∧
      E.code (Gen.CtFeSubBlocks.pcAt baseSub (Gen.CtFeSub.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hblNeg : CalleeFrame.BlSite E (Gen.CtFeNegWalk.pcAt baseNeg 7) (Gen.CtFeSubBlocks.pcAt baseSub 0) blNegW blNegImm)
    (hblSub : CalleeFrame.BlSite E (Gen.CtFeSubBlocks.pcAt baseSub 37) (Gen.CtFeNormWalk.pcAt baseNorm 0) blSubW blSubImm)
    (hretNeg8Low : (Gen.CtFeNegWalk.pcAt baseNeg 8).toNat < 2 ^ 55)
    (hretSub38Low : (Gen.CtFeSubBlocks.pcAt baseSub 38).toNat < 2 ^ 55)
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (hdisjA : ∀ j < 32, ¬ InFoot (sp1 - 16#64) 64 (aPtr + BitVec.ofNat 64 j))
    (hdisjR : ∀ j < 64, ¬ InFoot rPtr 32 (sp1 - 16#64 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeNegWalk.pcAt baseNeg 0) retPC
      (fun s => NegState E rPtr aPtr sp1 a s₀ s 0)
      (fun t => NegState E rPtr aPtr sp1 a s₀ t 10) := by
  have hret8Mem : ∃ rw, E.code (Gen.CtFeNegWalk.pcAt baseNeg 8) rw :=
    ⟨Gen.CtFeNeg.words 8, hcodeNeg 8 (by decide) (by decide)⟩
  have hdisjRS16 : ∀ j < 16, ¬ InFoot rPtr 32 (sp1 - 16#64 + BitVec.ofNat 64 j) :=
    fun j hj => hdisjR j (by omega)
  have hsubCallee : SubZeroCalleeContract E (Gen.CtFeSubBlocks.pcAt baseSub 0) (Gen.CtFeNegWalk.pcAt baseNeg 8)
      rPtr aPtr sp1 a s₀ := by
    intro u hAtU ⟨hx0, hx1, hx2, hlr, hsp, hcal, hw29, hw30, hstk, haR, hrR, hrW, hzero, hfe, hmem⟩
    have hsub := ct_fe_sub_linked E good hdet baseSub baseNorm (Gen.CtFeNegWalk.pcAt baseNeg 8)
      rPtr sp1 aPtr (sp1 - 16#64) Limbs4.zero a blSubW blSubImm u hlr
      hcodeSub hcodeNorm hblSub hretSub38Low hret8Mem hretNeg8Low hdisjRS16
    have hspSub : u.regs.SP_EL0 = sp1 - 16#64 + 16#64 := by rw [hsp]; bv_omega
    have hcalStk : CalleeFrame.StackBudget E u (sp1 - 16#64) 16 :=
      hstk.callee (calleeDepth := 16) (ownFrame := 48) (subDepth := 16) (by decide) (by decide)
    have hown := hstk.own (calleeDepth := 16) (ownFrame := 48) (by decide)
    have hzeroR : FeReadAccess u sp1 := by simpa using FeReadAccess.of_stackBudget hown 0 (by decide)
    have hdisjZ16 : ∀ j < 32, ¬ InFoot (sp1 - 16#64) 16 (sp1 + BitVec.ofNat 64 j) :=
      fun j hj => CalleeFrame.own_disj_callee (calleeDepth := 16) (ownFrame := 48) (subDepth := 16) hstk (by decide) (by omega)
    have hdisjA16 : ∀ j < 32, ¬ InFoot (sp1 - 16#64) 16 (aPtr + BitVec.ofNat 64 j) :=
      fun j hj => CalleeFrame.outside_disj_callee (calleeDepth := 16) (ownFrame := 48) (subDepth := 16) (by decide) (hdisjA j hj)
    have hent : SubEntry E rPtr sp1 aPtr (sp1 - 16#64) Limbs4.zero a u u :=
      ⟨rfl, hx0, hx1, hx2, hspSub, hzero, hfe, feCanonical_zero, haCan, hzeroR, haR, hrR, hrW,
       hcalStk, hdisjZ16, hdisjA16, hdisjRS16⟩
    obtain ⟨n, t, hrun, hAtT, hex⟩ := hsub u hAtU hent
    have hdisjROwn : ∀ off, 32 ≤ off → off + 8 ≤ 48 → ∀ j < 8,
        ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro off h32 h48 j hj
      have heq : sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j = sp1 - 16#64 + BitVec.ofNat 64 (16 + off + j) := by
        have h1 : sp1 = sp1 - 16#64 + 16#64 := by bv_omega
        rw [add_ofNat_assoc sp1 off j]; conv => lhs; rw [h1]
        rw [add_ofNat_assoc (sp1 - 16#64) 16 (off + j)]
        congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
      rw [heq]; exact hdisjR (16 + off + j) (by omega)
    refine ⟨n, t, hrun, hAtT,
      by rw [hex.sp]; bv_omega,
      fun reg hreg h19 h29 => (hex.callee reg hreg h19).trans (hcal reg hreg h19 h29),
      word64At_of_memEq (fun j hj => hex.memFrame _ (by rw [add_ofNat_assoc]; exact low_offset hown.low (by omega))
        (hdisjROwn 32 (by decide) (by decide) j hj)
        (by rw [add_ofNat_assoc]; exact CalleeFrame.own_disj_callee (calleeDepth := 16) (ownFrame := 48) (subDepth := 16) hstk (by decide) (by omega))) hw29,
      word64At_of_memEq (fun j hj => hex.memFrame _ (by rw [add_ofNat_assoc]; exact low_offset hown.low (by omega))
        (hdisjROwn 40 (by decide) (by decide) j hj)
        (by rw [add_ofNat_assoc]; exact CalleeFrame.own_disj_callee (calleeDepth := 16) (ownFrame := 48) (subDepth := 16) hstk (by decide) (by omega))) hw30,
      hstk.carry hrun.walk, hex.rRead, hex.rWrite, hex.res,
      fun q hlo hnotR hnotS =>
        (hex.memFrame q hlo hnotR (CalleeFrame.outside_disj_callee (calleeDepth := 16) (ownFrame := 48) (subDepth := 16) (by decide) hnotS)).trans
          (hmem q hlo hnotR hnotS)⟩
  have hbody := ct_fe_neg_contract E good hdet baseNeg (Gen.CtFeSubBlocks.pcAt baseSub 0) blNegW blNegImm
    hcodeNeg hblNeg rPtr aPtr sp1 a s₀ haCan hdisjA hsubCallee
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeNegWalk.pcAt baseNeg (Gen.CtFeNeg.count - 1)) retPC :=
    ⟨by rw [← show Gen.CtFeNeg.words 10 = CalleeFrame.retX30Word by decide +kernel]; exact hcodeNeg 10 (by decide) (by decide), hretMem, hretLow⟩
  refine CalleeFrame.compose_ret good hdet hbody hretSite
    (fun s ⟨_, hcal, _, _, _, _, _⟩ => (hcal 30 (by decide) (by decide)).trans hlr0)
    (fun s t ⟨hsp, hcal, hstk, hrR, hrW, hfe, hmem⟩ hrp hw =>
      ⟨hrp.sp.trans hsp, fun reg hreg h19 => hrp.gpr.symm ▸ hcal reg hreg h19,
       hstk.carry hw, hrR.carry hw, hrW.carry hw, feMemAt_of_ret hrW.low hrp hfe,
       fun q hlo hnotR hnotS => by rw [hrp.frame q, el0ReadByte_seeReset, hmem q hlo hnotR hnotS]⟩)

/-! ### 4. Depth-3 linked contract (`SqrN` → `Sqr` → `Mul` → `Norm`) -/

theorem ct_fe_sqr_n_linked_body
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseSqrN baseSqr baseMul baseNorm rPtr aPtr sp1 : BitVec 64)
    (a : Limbs4) (n : Nat) (hn : n < 2 ^ 32)
    (blSnW : BitVec 32) (blSnImm : BitVec 26)
    (blSqrW : BitVec 32) (blSqrImm : BitVec 26)
    (blMulW : BitVec 32) (blMulImm : BitVec 26) (s₀ : State)
    (hcodeSqrN : ∀ i < Gen.CtFeSqrN.count, i ≠ 13 → E.code (Gen.CtFeSqrNRegion.pcAt baseSqrN i) (Gen.CtFeSqrN.words i))
    (hcodeSqr : ∀ i < Gen.CtFeSqr.count, i ≠ 3 → E.code (Gen.CtFeSqrWalk.pcAt baseSqr i) (Gen.CtFeSqr.words i))
    (hcodeMul : Gen.CtFeMulBlocks.CodeAt E baseMul ∧
      E.code (Gen.CtFeMulBlocks.pcAt baseMul (Gen.CtFeMul.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hblSn : CalleeFrame.BlSite E (Gen.CtFeSqrNRegion.pcAt baseSqrN 13) (Gen.CtFeSqrWalk.pcAt baseSqr 0) blSnW blSnImm)
    (hblSqr : CalleeFrame.BlSite E (Gen.CtFeSqrWalk.pcAt baseSqr 3) (Gen.CtFeMulBlocks.pcAt baseMul 0) blSqrW blSqrImm)
    (hblMul : CalleeFrame.BlSite E (Gen.CtFeMulBlocks.pcAt baseMul 126) (Gen.CtFeNormWalk.pcAt baseNorm 0) blMulW blMulImm)
    (hbaseSnLow : (baseSqrN + Gen.CtFeSqrN.entry).toNat + 4 * Gen.CtFeSqrN.count ≤ 2 ^ 55)
    (hretSn14Low : (Gen.CtFeSqrNRegion.pcAt baseSqrN 14).toNat < 2 ^ 55)
    (hretSqr4Low : (Gen.CtFeSqrWalk.pcAt baseSqr 4).toNat < 2 ^ 55)
    (hretMul127Low : (Gen.CtFeMulBlocks.pcAt baseMul 127).toNat < 2 ^ 55)
    (hdisjAS : ∀ j < 32, ¬ InFoot (sp1 - 80#64) 144 (aPtr + BitVec.ofNat 64 j))
    (hdisjSR : ∀ j < 64, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeSqrNRegion.pcAt baseSqrN 0) (Gen.CtFeSqrNRegion.pcAt baseSqrN (Gen.CtFeSqrN.count - 1))
      (fun s => SqrNFrontState E rPtr aPtr sp1 a n s₀ s 0)
      (fun t => SqrNTailState E rPtr sp1 (feSqrN a n) s₀ t 7) := by
  have hret14Mem : ∃ rw, E.code (Gen.CtFeSqrNRegion.pcAt baseSqrN 14) rw :=
    ⟨Gen.CtFeSqrN.words 14, hcodeSqrN 14 (by decide) (by decide)⟩
  have hsqrCallee : SqrInPlaceCalleeContract E (Gen.CtFeSqrWalk.pcAt baseSqr 0) (Gen.CtFeSqrNRegion.pcAt baseSqrN 14)
      sp1 rPtr s₀ := by
    intro curVal cnt u hAtU ⟨hx0, hx1, hx19, hx20, hlr, hsp, hcal, hw29, hw30, hw20, hw19, hstk, hrW, hfe, hmem⟩
    have hown := hstk.own (calleeDepth := 80) (ownFrame := 64) (by decide)
    have hcalStk : CalleeFrame.StackBudget E u (sp1 - 80#64) 80 :=
      hstk.callee (calleeDepth := 80) (ownFrame := 64) (subDepth := 80) (by decide) (by decide)
    have hspSqr : sp1 - 16#64 - 64#64 = sp1 - 80#64 := by bv_omega
    have hdisjSp80 : ∀ j < 32, ¬ InFoot (sp1 - 16#64 - 64#64) 80 (sp1 + BitVec.ofNat 64 j) := by
      intro j hj; rw [hspSqr]
      exact CalleeFrame.own_disj_callee (calleeDepth := 80) (ownFrame := 64) (subDepth := 80) hstk (by decide) (by omega)
    have hdisjSp80R : ∀ j < 80, ¬ InFoot sp1 32 (sp1 - 16#64 - 64#64 + BitVec.ofNat 64 j) := by
      have h1 : ∀ j < 32, ¬ InFoot (sp1 - 80#64) 80 (sp1 + BitVec.ofNat 64 j) :=
        fun j hj => CalleeFrame.own_disj_callee (calleeDepth := 80) (ownFrame := 64) (subDepth := 80) hstk (by decide) (by omega)
      have h2 := not_inFoot_of_symm (by have := hown.low; omega) hcalStk.low h1
      intro j hj; rw [hspSqr]; exact h2 j hj
    have hsqr := ct_fe_sqr_linked E good hdet baseSqr baseMul baseNorm (Gen.CtFeSqrNRegion.pcAt baseSqrN 14)
      sp1 sp1 (sp1 - 16#64) curVal blSqrW blSqrImm blMulW blMulImm u hlr
      hcodeSqr hcodeMul hcodeNorm hblSqr hblMul hretSqr4Low hretMul127Low hret14Mem hretSn14Low
      hdisjSp80 hdisjSp80R
    have hspEq : u.regs.SP_EL0 = sp1 - 16#64 + 16#64 := by rw [hsp]; bv_omega
    have hspR : FeReadAccess u sp1 := by simpa using FeReadAccess.of_stackBudget hown 0 (by decide)
    have hspW : FeWriteAccess E u sp1 := by simpa using FeWriteAccess.of_stackBudget hown 0 (by decide)
    have hpre : SqrState E sp1 sp1 (sp1 - 16#64) curVal u u 0 :=
      ⟨hx0, hx1, hspEq, fun _ _ _ => rfl, hspSqr ▸ hcalStk, hspR, hspR, hspW, hfe, fun _ _ => rfl⟩
    obtain ⟨m, t, hrun, hAtT, hspT, hcalT, _, _, _, hfeT, hmemT⟩ := hsqr u hAtU hpre
    have hslot : ∀ off, 32 ≤ off → off + 8 ≤ 64 → ∀ j < 8,
        el0ReadByte? t (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        el0ReadByte? u (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro off h32 h64 j hj
      have hdisj0 := inFoot_disj_slots hown.low (off1 := off) (n1 := 8) (off2 := 0) (n2 := 32) (by omega) (by decide) (Or.inr h32) j hj
      simp only [BitVec.add_zero] at hdisj0
      have hdisjCal : ¬ InFoot (sp1 - 16#64 - 64#64) 80 (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
        rw [hspSqr, add_ofNat_assoc]
        exact CalleeFrame.own_disj_callee (calleeDepth := 80) (ownFrame := 64) (subDepth := 80) hstk (by decide) (by omega)
      exact hmemT _ (by rw [add_ofNat_assoc]; exact low_offset hown.low (by omega)) hdisj0 hdisjCal
    refine ⟨m, t, hrun, hAtT,
      (hcalT 19 (by decide) (by decide)).trans hx19,
      (hcalT 20 (by decide) (by decide)).trans hx20,
      by rw [hspT]; bv_omega,
      fun reg hreg h21 h29 => (hcalT reg hreg (by omega)).trans (hcal reg hreg h21 h29),
      word64At_of_memEq (hslot 32 (by decide) (by decide)) hw29,
      word64At_of_memEq (hslot 40 (by decide) (by decide)) hw30,
      word64At_of_memEq (hslot 48 (by decide) (by decide)) hw20,
      word64At_of_memEq (hslot 56 (by decide) (by decide)) hw19,
      hstk.carry hrun.walk, hrW.carry hrun.walk, hfeT,
      fun q hlo hnotS => by
        have hnotSp : ¬ InFoot sp1 32 q := by
          have heq : sp1 - 80#64 + BitVec.ofNat 64 80 = sp1 := by bv_omega
          rw [← heq]; exact CalleeFrame.disj_sub_window (by decide : 80 + 32 ≤ 144) hnotS
        have hnotCal : ¬ InFoot (sp1 - 16#64 - 64#64) 80 q := by
          rw [hspSqr]
          exact CalleeFrame.outside_disj_callee (calleeDepth := 80) (ownFrame := 64) (subDepth := 80) (by decide) hnotS
        exact (hmemT q hlo hnotSp hnotCal).trans (hmem q hlo hnotS)⟩
  have hbody := ct_fe_sqr_n_contract E good hdet baseSqrN (Gen.CtFeSqrWalk.pcAt baseSqr 0) blSnW blSnImm
    hcodeSqrN hblSn hbaseSnLow rPtr aPtr sp1 a n hn s₀ hdisjAS hdisjSR hsqrCallee
  exact hbody

/-- End-to-end call-to-LR contract for `ct_fe_sqr_n` (144B = 64B own + 80B `ct_fe_sqr`) with
`ct_fe_sqr`, `ct_fe_mul`, and `ct_fe_norm` discharged. -/
theorem ct_fe_sqr_n_linked
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseSqrN baseSqr baseMul baseNorm retPC rPtr aPtr sp1 : BitVec 64)
    (a : Limbs4) (n : Nat) (hn : n < 2 ^ 32)
    (blSnW : BitVec 32) (blSnImm : BitVec 26)
    (blSqrW : BitVec 32) (blSqrImm : BitVec 26)
    (blMulW : BitVec 32) (blMulImm : BitVec 26) (s₀ : State)
    (hlr0 : s₀.regs.gpr[30] = retPC)
    (hcodeSqrN : ∀ i < Gen.CtFeSqrN.count, i ≠ 13 → E.code (Gen.CtFeSqrNRegion.pcAt baseSqrN i) (Gen.CtFeSqrN.words i))
    (hcodeSqr : ∀ i < Gen.CtFeSqr.count, i ≠ 3 → E.code (Gen.CtFeSqrWalk.pcAt baseSqr i) (Gen.CtFeSqr.words i))
    (hcodeMul : Gen.CtFeMulBlocks.CodeAt E baseMul ∧
      E.code (Gen.CtFeMulBlocks.pcAt baseMul (Gen.CtFeMul.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hblSn : CalleeFrame.BlSite E (Gen.CtFeSqrNRegion.pcAt baseSqrN 13) (Gen.CtFeSqrWalk.pcAt baseSqr 0) blSnW blSnImm)
    (hblSqr : CalleeFrame.BlSite E (Gen.CtFeSqrWalk.pcAt baseSqr 3) (Gen.CtFeMulBlocks.pcAt baseMul 0) blSqrW blSqrImm)
    (hblMul : CalleeFrame.BlSite E (Gen.CtFeMulBlocks.pcAt baseMul 126) (Gen.CtFeNormWalk.pcAt baseNorm 0) blMulW blMulImm)
    (hbaseSnLow : (baseSqrN + Gen.CtFeSqrN.entry).toNat + 4 * Gen.CtFeSqrN.count ≤ 2 ^ 55)
    (hretSn14Low : (Gen.CtFeSqrNRegion.pcAt baseSqrN 14).toNat < 2 ^ 55)
    (hretSqr4Low : (Gen.CtFeSqrWalk.pcAt baseSqr 4).toNat < 2 ^ 55)
    (hretMul127Low : (Gen.CtFeMulBlocks.pcAt baseMul 127).toNat < 2 ^ 55)
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (hdisjAS : ∀ j < 32, ¬ InFoot (sp1 - 80#64) 144 (aPtr + BitVec.ofNat 64 j))
    (hdisjSR : ∀ j < 64, ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeSqrNRegion.pcAt baseSqrN 0) retPC
      (fun s => SqrNFrontState E rPtr aPtr sp1 a n s₀ s 0)
      (fun t => SqrNTailState E rPtr sp1 (feSqrN a n) s₀ t 7) := by
  have hbody := ct_fe_sqr_n_linked_body E good hdet baseSqrN baseSqr baseMul baseNorm rPtr aPtr sp1 a n hn
    blSnW blSnImm blSqrW blSqrImm blMulW blMulImm s₀ hcodeSqrN hcodeSqr hcodeMul hcodeNorm hblSn hblSqr
    hblMul hbaseSnLow hretSn14Low hretSqr4Low hretMul127Low hdisjAS hdisjSR
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeSqrNRegion.pcAt baseSqrN (Gen.CtFeSqrN.count - 1)) retPC :=
    ⟨by rw [← show Gen.CtFeSqrN.words 23 = CalleeFrame.retX30Word by decide +kernel]; exact hcodeSqrN 23 (by decide) (by decide), hretMem, hretLow⟩
  refine CalleeFrame.compose_ret good hdet hbody hretSite
    (fun s ⟨_, hcal, _, _, _, _⟩ => (hcal 30 (by decide) (by decide)).trans hlr0)
    (fun s t ⟨hsp, hcal, hfe, hstk, hrW, hmem⟩ hrp hw =>
      ⟨hrp.sp.trans hsp, fun reg hreg h19 => hrp.gpr.symm ▸ hcal reg hreg h19,
       feMemAt_of_ret hrW.w.low hrp hfe, hstk.carry hw, hrW.carry hw,
       fun q hlo hnotR hnotS => by rw [hrp.frame q, el0ReadByte_seeReset, hmem q hlo hnotR hnotS]⟩)

/-! ### 5. Depth-4 linked contract (`Inv` → `Sqr`, `SqrN`, `Mul` → `Norm`, all 30 call sites) -/

private theorem invSlot_offset (aPtr sp1 : BitVec 64) {k : Nat} (hk1 : 1 ≤ k) (hk7 : k < 7) :
    ∃ m : Nat, m = 2 * (6 - k) ∧ 16 * m + 32 ≤ 192 ∧ invSlotPtr aPtr sp1 k = sp1 + BitVec.ofNat 64 (16 * m) := by
  match k, hk1, hk7 with
  | 1, _, _ => exact ⟨10, rfl, by decide, rfl⟩
  | 2, _, _ => exact ⟨8, rfl, by decide, rfl⟩
  | 3, _, _ => exact ⟨6, rfl, by decide, rfl⟩
  | 4, _, _ => exact ⟨4, rfl, by decide, rfl⟩
  | 5, _, _ => exact ⟨2, rfl, by decide, rfl⟩
  | 6, _, _ => exact ⟨0, rfl, by decide, (BitVec.add_zero sp1).symm⟩
  | 0, h, _ => omega
  | _ + 7, _, h => omega

private theorem invSlot_read {E : Env} {s : State} {rPtr aPtr sp1 : BitVec 64}
    (hacc : InvAccess E s rPtr aPtr sp1) {k : Nat} (hk7 : k < 7) :
    FeReadAccess s (invSlotPtr aPtr sp1 k) := by
  by_cases h0 : k = 0
  · subst h0; exact hacc.aRead
  · obtain ⟨m, hmeq, hm, heq⟩ := invSlot_offset aPtr sp1 (by omega) hk7
    rw [heq]; exact FeReadAccess.of_stackBudget hacc.own m (by omega)

private theorem invSlot_write {E : Env} {s : State} {rPtr aPtr sp1 : BitVec 64}
    (hacc : InvAccess E s rPtr aPtr sp1) {k : Nat} (hk1 : 1 ≤ k) (hk7 : k < 7) :
    FeWriteAccess E s (invSlotPtr aPtr sp1 k) := by
  obtain ⟨m, hmeq, hm, heq⟩ := invSlot_offset aPtr sp1 hk1 hk7
  rw [heq]; exact FeWriteAccess.of_stackBudget hacc.own m (by omega)

private theorem invSlot_disj_callee {E : Env} {s : State} {rPtr aPtr sp1 : BitVec 64}
    (hacc : InvAccess E s rPtr aPtr sp1)
    (hdisjAS : ∀ j < 32, ¬ InFoot (sp1 - 144#64) 368 (aPtr + BitVec.ofNat 64 j))
    {subDepth : Nat} (hle : subDepth ≤ 144) {k : Nat} (hk7 : k < 7) :
    ∀ j < 32, ¬ InFoot (sp1 - BitVec.ofNat 64 subDepth) subDepth (invSlotPtr aPtr sp1 k + BitVec.ofNat 64 j) := by
  by_cases h0 : k = 0
  · subst h0
    exact fun j hj => CalleeFrame.outside_disj_callee (calleeDepth := 144) (ownFrame := 224) (subDepth := subDepth) hle (hdisjAS j hj)
  · obtain ⟨m, hmeq, hm, heq⟩ := invSlot_offset aPtr sp1 (by omega) hk7
    intro j hj; rw [heq, add_ofNat_assoc]
    exact CalleeFrame.own_disj_callee (calleeDepth := 144) (ownFrame := 224) (subDepth := subDepth) hacc.budget hle (by omega)

private theorem invSlot_disj_slot {aPtr sp1 : BitVec 64} (hlow224 : sp1.toNat + 224 ≤ 2 ^ 55)
    (hdisjAS : ∀ j < 32, ¬ InFoot (sp1 - 144#64) 368 (aPtr + BitVec.ofNat 64 j))
    {dst k : Nat} (hd1 : 1 ≤ dst) (hd7 : dst < 7) (hk7 : k < 7) (hne : k ≠ dst) :
    ∀ j < 32, ¬ InFoot (invSlotPtr aPtr sp1 dst) 32 (invSlotPtr aPtr sp1 k + BitVec.ofNat 64 j) := by
  obtain ⟨md, hmdeq, hmd, hdeq⟩ := invSlot_offset aPtr sp1 hd1 hd7
  by_cases h0 : k = 0
  · subst h0; intro j hj hinf
    apply hdisjAS j hj
    have h1 : InFoot sp1 224 (aPtr + BitVec.ofNat 64 j) := by
      rw [hdeq] at hinf; exact inFoot_sub (by omega) hinf
    have heq : sp1 = sp1 - 144#64 + BitVec.ofNat 64 144 := by bv_omega
    rw [heq] at h1; exact CalleeFrame.inFoot_sub_window (by decide : 144 + 224 ≤ 368) h1
  · obtain ⟨mk, hmkeq, hmk, hkeq⟩ := invSlot_offset aPtr sp1 (by omega) hk7
    have hsep : 16 * mk + 32 ≤ 16 * md ∨ 16 * md + 32 ≤ 16 * mk := by
      omega
    intro j hj; rw [hdeq, hkeq]
    exact inFoot_disj_slots hlow224 (by omega) (by omega) hsep j hj

private theorem invSlot_disj_saved {aPtr sp1 : BitVec 64} (hlow224 : sp1.toNat + 224 ≤ 2 ^ 55)
    {dst off : Nat} (hd1 : 1 ≤ dst) (hd7 : dst < 7) (h192 : 192 ≤ off) (h224 : off + 8 ≤ 224) :
    ∀ j < 8, ¬ InFoot (invSlotPtr aPtr sp1 dst) 32 (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  obtain ⟨md, hmdeq, hmd, hdeq⟩ := invSlot_offset aPtr sp1 hd1 hd7
  intro j hj; rw [hdeq]
  exact inFoot_disj_slots hlow224 (by omega) (by omega) (Or.inr (by omega)) j hj

private theorem invSlot_not_outside {aPtr sp1 q : BitVec 64} {dst : Nat} (hd1 : 1 ≤ dst) (hd7 : dst < 7)
    (hnot : ¬ InFoot (sp1 - 144#64) 368 q) : ¬ InFoot (invSlotPtr aPtr sp1 dst) 32 q := by
  obtain ⟨md, hmdeq, hmd, hdeq⟩ := invSlot_offset aPtr sp1 hd1 hd7
  rw [hdeq]
  have heq : sp1 + BitVec.ofNat 64 (16 * md) = sp1 - 144#64 + BitVec.ofNat 64 (144 + 16 * md) := by
    have h1 : sp1 = sp1 - 144#64 + 144#64 := by bv_omega
    conv => lhs; rw [h1]
    exact add_ofNat_assoc (sp1 - 144#64) 144 (16 * md)
  rw [heq]
  exact CalleeFrame.disj_sub_window (by omega) hnot

/-- The linked inversion walk up to the final return, with all 30 calls discharged. -/
theorem ct_fe_inv_linked_body
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseInv baseSqrN baseSqr baseMul baseNorm rPtr aPtr sp1 : BitVec 64)
    (a : Limbs4)
    (blSnW : BitVec 32) (blSnImm : BitVec 26)
    (blSqrW : BitVec 32) (blSqrImm : BitVec 26)
    (blMulW : BitVec 32) (blMulImm : BitVec 26) (s₀ : State)
    (hlinks : InvLinks E baseInv (Gen.CtFeSqrWalk.pcAt baseSqr 0) (Gen.CtFeSqrNRegion.pcAt baseSqrN 0) (Gen.CtFeMulBlocks.pcAt baseMul 0))
    (hcodeSqrN : ∀ i < Gen.CtFeSqrN.count, i ≠ 13 → E.code (Gen.CtFeSqrNRegion.pcAt baseSqrN i) (Gen.CtFeSqrN.words i))
    (hcodeSqr : ∀ i < Gen.CtFeSqr.count, i ≠ 3 → E.code (Gen.CtFeSqrWalk.pcAt baseSqr i) (Gen.CtFeSqr.words i))
    (hcodeMul : Gen.CtFeMulBlocks.CodeAt E baseMul ∧
      E.code (Gen.CtFeMulBlocks.pcAt baseMul (Gen.CtFeMul.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hblSn : CalleeFrame.BlSite E (Gen.CtFeSqrNRegion.pcAt baseSqrN 13) (Gen.CtFeSqrWalk.pcAt baseSqr 0) blSnW blSnImm)
    (hblSqr : CalleeFrame.BlSite E (Gen.CtFeSqrWalk.pcAt baseSqr 3) (Gen.CtFeMulBlocks.pcAt baseMul 0) blSqrW blSqrImm)
    (hblMul : CalleeFrame.BlSite E (Gen.CtFeMulBlocks.pcAt baseMul 126) (Gen.CtFeNormWalk.pcAt baseNorm 0) blMulW blMulImm)
    (hbaseSnLow : (baseSqrN + Gen.CtFeSqrN.entry).toNat + 4 * Gen.CtFeSqrN.count ≤ 2 ^ 55)
    (hretSn14Low : (Gen.CtFeSqrNRegion.pcAt baseSqrN 14).toNat < 2 ^ 55)
    (hretSqr4Low : (Gen.CtFeSqrWalk.pcAt baseSqr 4).toNat < 2 ^ 55)
    (hretMul127Low : (Gen.CtFeMulBlocks.pcAt baseMul 127).toNat < 2 ^ 55)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55) (hrLow : rPtr.toNat + 32 ≤ 2 ^ 55)
    (hdisjAS : ∀ j < 32, ¬ InFoot (sp1 - 144#64) 368 (aPtr + BitVec.ofNat 64 j))
    (hdisjRS : ∀ j < 368, ¬ InFoot rPtr 32 (sp1 - 144#64 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeInvWalk.pcAt baseInv 0) (Gen.CtFeInvWalk.pcAt baseInv (Gen.CtFeInv.count - 1))
      (InvPre E rPtr aPtr sp1 a s₀)
      (InvPost E rPtr aPtr sp1 a s₀) := by
  have hret123Mem : ∃ rw, E.code (Gen.CtFeInvWalk.pcAt baseInv 123) rw :=
    ⟨Gen.CtFeInv.words 123, hlinks.code 123 (by decide) (by decide)⟩
  have hret123Low : (Gen.CtFeInvWalk.pcAt baseInv 123).toNat < 2 ^ 55 := by
    have hbaseInvLow := hlinks.low
    unfold Gen.CtFeInvWalk.pcAt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hcnt : Gen.CtFeInv.count = 127 := rfl; rw [hcnt] at hbaseInvLow; omega
  have hdisjRS64 : ∀ j < 64, ¬ InFoot rPtr 32 (sp1 - 64#64 + BitVec.ofNat 64 j) := by
    intro j hj
    have heq : sp1 - 64#64 + BitVec.ofNat 64 j = sp1 - 144#64 + BitVec.ofNat 64 (80 + j) := by
      have h1 : sp1 - 64#64 = sp1 - 144#64 + 80#64 := by bv_omega
      conv => lhs; rw [h1]
      exact add_ofNat_assoc (sp1 - 144#64) 80 j
    rw [heq]; exact hdisjRS (80 + j) (by omega)
  -- Helper: rebuild InvFrame + InvSlots after a slot-writing callee (dst ∈ 1..6, callee stack [sp1 - subDepth, sp1))
  have rebuildInvSlot : ∀ {u t : State} {dst : Nat} {subDepth : Nat}
      {live : Nat → Prop} {env : Nat → Limbs4} {newVal : Limbs4},
      1 ≤ dst → dst < 7 → subDepth ≤ 144 →
      InvFrame E rPtr aPtr sp1 s₀ u → InvSlots u aPtr sp1 live env →
      Walks (seeReset u) (seeReset t) →
      t.regs.SP_EL0 = sp1 →
      (∀ reg (hr : reg < 31), 19 ≤ reg → t.regs.gpr[reg] = u.regs.gpr[reg]) →
      FeMemAt t (invSlotPtr aPtr sp1 dst) newVal →
      (∀ q : BitVec 64, Untagged q → ¬ InFoot (invSlotPtr aPtr sp1 dst) 32 q →
        ¬ InFoot (sp1 - BitVec.ofNat 64 subDepth) subDepth q → el0ReadByte? t q = el0ReadByte? u q) →
      InvFrame E rPtr aPtr sp1 s₀ t ∧
      InvSlots t aPtr sp1 (fun k => k = dst ∨ live k) (fun k => if k = dst then newVal else env k) := by
    intro u t dst subDepth live env newVal hd1 hd7 hle hf hslots hw hspT hcalT hfeNew hmemT
    have hown := hf.stk.own
    have hsaved : ∀ off, 192 ≤ off → off + 8 ≤ 224 → ∀ j < 8,
        el0ReadByte? t (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        el0ReadByte? u (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro off h192 h224 j hj
      exact hmemT _ (by rw [add_ofNat_assoc]; exact low_offset hown.low (by omega))
        (invSlot_disj_saved hown.low hd1 hd7 h192 h224 j hj)
        (by rw [add_ofNat_assoc]; exact CalleeFrame.own_disj_callee (calleeDepth := 144) (ownFrame := 224) (subDepth := subDepth) hf.stk.budget hle (by omega))
    refine ⟨{
      x19 := (hcalT 19 (by decide) (by decide)).trans hf.x19
      x20 := (hcalT 20 (by decide) (by decide)).trans hf.x20
      x29 := (hcalT 29 (by decide) (by decide)).trans hf.x29
      sp := hspT
      callee := fun reg hreg h21 h29 => (hcalT reg hreg (by omega)).trans (hf.callee reg hreg h21 h29)
      w29 := word64At_of_memEq (hsaved 192 (by decide) (by decide)) hf.w29
      w30 := word64At_of_memEq (hsaved 200 (by decide) (by decide)) hf.w30
      w20 := word64At_of_memEq (hsaved 208 (by decide) (by decide)) hf.w20
      w19 := word64At_of_memEq (hsaved 216 (by decide) (by decide)) hf.w19
      stk := hf.stk.carry hw
      memFrame := fun q hlo hnotR hnotS =>
        (hmemT q hlo (invSlot_not_outside hd1 hd7 hnotS)
          (CalleeFrame.outside_disj_callee (calleeDepth := 144) (ownFrame := 224) (subDepth := subDepth) hle hnotS)).trans
          (hf.memFrame q hlo hnotR hnotS)
    }, fun k hk hl => ?_⟩
    by_cases hkd : k = dst
    · subst hkd; simp only [↓reduceIte]; exact hfeNew
    · simp only [hkd, ↓reduceIte]
      have hlk : live k := hl.resolve_left hkd
      have hkLow := (invSlot_read hf.stk hk).low
      exact feMemAt_of_memEq (fun j hj =>
        hmemT _ (low_offset hkLow hj)
          (invSlot_disj_slot hown.low hdisjAS hd1 hd7 hk hkd j hj)
          (invSlot_disj_callee hf.stk hdisjAS hle hk j hj)) (hslots k hk hlk)
  -- 1. Discharge InvSqrCalleeContract (subDepth = 80)
  have hsqrCallee : InvSqrCalleeContract E (Gen.CtFeSqrWalk.pcAt baseSqr 0) rPtr aPtr sp1 s₀ := by
    intro retInvPC dst src live env hretInvMem hretInvLow hd1 hd7 hs7 hl u hAtU ⟨hx0, hx1, hlr, hf, hslots⟩
    have hspSqr : sp1 - 16#64 - 64#64 = sp1 - 80#64 := by bv_omega
    have hcalStk : CalleeFrame.StackBudget E u (sp1 - 80#64) 80 :=
      hf.stk.budget.callee (calleeDepth := 144) (ownFrame := 224) (subDepth := 80) (by decide) (by decide)
    have hdisjSrc : ∀ j < 32, ¬ InFoot (sp1 - 16#64 - 64#64) 80 (invSlotPtr aPtr sp1 src + BitVec.ofNat 64 j) := by
      intro j hj; rw [hspSqr]; exact invSlot_disj_callee hf.stk hdisjAS (by decide) hs7 j hj
    have hdisjDst : ∀ j < 80, ¬ InFoot (invSlotPtr aPtr sp1 dst) 32 (sp1 - 16#64 - 64#64 + BitVec.ofNat 64 j) := by
      have h1 := invSlot_disj_callee hf.stk hdisjAS (subDepth := 80) (by decide) hd7
      have h2 := not_inFoot_of_symm (invSlot_read hf.stk hd7).low hcalStk.low h1
      intro j hj; rw [hspSqr]; exact h2 j hj
    have hsqr := ct_fe_sqr_linked E good hdet baseSqr baseMul baseNorm retInvPC
      (invSlotPtr aPtr sp1 dst) (invSlotPtr aPtr sp1 src) (sp1 - 16#64) (env src)
      blSqrW blSqrImm blMulW blMulImm u hlr
      hcodeSqr hcodeMul hcodeNorm hblSqr hblMul hretSqr4Low hretMul127Low hretInvMem hretInvLow
      hdisjSrc hdisjDst
    have hspEq : u.regs.SP_EL0 = sp1 - 16#64 + 16#64 := by rw [hf.sp]; bv_omega
    obtain ⟨n, t, hrun, hAtT, hspT, hcalT, _, _, _, hfeT, hmemT⟩ := hsqr u hAtU
      ⟨hx0, hx1, hspEq, fun _ _ _ => rfl, hspSqr ▸ hcalStk,
       invSlot_read hf.stk hs7, invSlot_read hf.stk hd7, invSlot_write hf.stk hd1 hd7,
       hslots src hs7 hl, fun _ _ => rfl⟩
    have ⟨hfT, hslT⟩ := rebuildInvSlot (subDepth := 80) hd1 hd7 (by decide) hf hslots hrun.walk
      (by rw [hspT]; bv_omega) hcalT hfeT (fun q hlo hnotD hnotC => hmemT q hlo hnotD (by rw [hspSqr]; exact hnotC))
    exact ⟨n, t, hrun, hAtT, hfT, hslT⟩
  -- 2. Discharge InvSqrNCalleeContract (subDepth = 144)
  have hsqrNCallee : InvSqrNCalleeContract E (Gen.CtFeSqrNRegion.pcAt baseSqrN 0) rPtr aPtr sp1 s₀ := by
    intro retInvPC dst src cnt live env hretInvMem hretInvLow hd1 hd7 hs7 hc1 hc16 hl u hAtU ⟨hx0, hx1, hx2, hlr, hf, hslots⟩
    have hspSn : sp1 - 64#64 - 80#64 = sp1 - 144#64 := by bv_omega
    have hcalStk : CalleeFrame.StackBudget E u (sp1 - 144#64) 144 :=
      hf.stk.budget.callee (calleeDepth := 144) (ownFrame := 224) (subDepth := 144) (by decide) (by decide)
    have hdisjSrc : ∀ j < 32, ¬ InFoot (sp1 - 64#64 - 80#64) 144 (invSlotPtr aPtr sp1 src + BitVec.ofNat 64 j) := by
      intro j hj; rw [hspSn]; exact invSlot_disj_callee hf.stk hdisjAS (by decide) hs7 j hj
    have hdisjDst64 : ∀ j < 64, ¬ InFoot (invSlotPtr aPtr sp1 dst) 32 (sp1 - 64#64 + BitVec.ofNat 64 j) := by
      have hcal64 : CalleeFrame.StackBudget E u (sp1 - 64#64) 64 :=
        hf.stk.budget.callee (calleeDepth := 144) (ownFrame := 224) (subDepth := 64) (by decide) (by decide)
      exact not_inFoot_of_symm (invSlot_read hf.stk hd7).low hcal64.low
        (invSlot_disj_callee hf.stk hdisjAS (subDepth := 64) (by decide) hd7)
    have hsqrN := ct_fe_sqr_n_linked E good hdet baseSqrN baseSqr baseMul baseNorm retInvPC
      (invSlotPtr aPtr sp1 dst) (invSlotPtr aPtr sp1 src) (sp1 - 64#64) (env src) cnt (by omega)
      blSnW blSnImm blSqrW blSqrImm blMulW blMulImm u hlr
      hcodeSqrN hcodeSqr hcodeMul hcodeNorm hblSn hblSqr hblMul hbaseSnLow hretSn14Low hretSqr4Low hretMul127Low
      hretInvMem hretInvLow hdisjSrc hdisjDst64
    have hspEq : u.regs.SP_EL0 = sp1 - 64#64 + 64#64 := by rw [hf.sp]; bv_omega
    have hx2_32 : u.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 cnt := by
      rw [hx2]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat]; omega
    obtain ⟨n, t, hrun, hAtT, hspT, hcalT, hfeT, _, _, hmemT⟩ := hsqrN u hAtU
      ⟨hx0, hx1, hx2_32, hspEq, fun _ _ _ => rfl, hspSn ▸ hcalStk,
       invSlot_read hf.stk hs7, ⟨invSlot_read hf.stk hd7, invSlot_write hf.stk hd1 hd7⟩,
       hslots src hs7 hl, fun _ _ => rfl⟩
    have ⟨hfT, hslT⟩ := rebuildInvSlot (subDepth := 144) hd1 hd7 (by decide) hf hslots hrun.walk
      (by rw [hspT]; bv_omega) hcalT hfeT (fun q hlo hnotD hnotC => hmemT q hlo hnotD (by rw [hspSn]; exact hnotC))
    refine ⟨n, t, hrun, hAtT, hfT, fun k hk hlk => ?_⟩
    rw [evalLimbs_sqN env dst src cnt hc1 k]
    exact hslT k hk hlk
  -- 3. Discharge InvMulSlotCalleeContract (subDepth = 64)
  have hmulSlotCallee : InvMulSlotCalleeContract E (Gen.CtFeMulBlocks.pcAt baseMul 0) rPtr aPtr sp1 s₀ := by
    intro retInvPC dst lhs rhs live env hretInvMem hretInvLow hd1 hd7 hl7 hr7 hll hlr' u hAtU ⟨hx0, hx1, hx2, hlr, hf, hslots⟩
    have hcalStk : CalleeFrame.StackBudget E u (sp1 - 64#64) 64 :=
      hf.stk.budget.callee (calleeDepth := 144) (ownFrame := 224) (subDepth := 64) (by decide) (by decide)
    have hdisjL : ∀ j < 32, ¬ InFoot (sp1 - 64#64) 64 (invSlotPtr aPtr sp1 lhs + BitVec.ofNat 64 j) :=
      invSlot_disj_callee hf.stk hdisjAS (by decide) hl7
    have hdisjR : ∀ j < 32, ¬ InFoot (sp1 - 64#64) 64 (invSlotPtr aPtr sp1 rhs + BitVec.ofNat 64 j) :=
      invSlot_disj_callee hf.stk hdisjAS (by decide) hr7
    have hdisjD : ∀ j < 64, ¬ InFoot (invSlotPtr aPtr sp1 dst) 32 (sp1 - 64#64 + BitVec.ofNat 64 j) :=
      not_inFoot_of_symm (invSlot_read hf.stk hd7).low hcalStk.low
        (invSlot_disj_callee hf.stk hdisjAS (subDepth := 64) (by decide) hd7)
    have hmul := ct_fe_mul_linked E good hdet baseMul baseNorm retInvPC
      (invSlotPtr aPtr sp1 dst) (invSlotPtr aPtr sp1 lhs) (invSlotPtr aPtr sp1 rhs) (sp1 - 64#64)
      (env lhs) (env rhs) blMulW blMulImm u hlr
      hcodeMul hcodeNorm hblMul hretMul127Low hretInvMem hretInvLow hdisjD
    have hspEq : u.regs.SP_EL0 = sp1 - 64#64 + 64#64 := by rw [hf.sp]; bv_omega
    obtain ⟨n, t, hrun, hAtT, hex⟩ := hmul u hAtU
      ⟨rfl, hx0, hx1, hx2, hspEq, hcalStk,
       invSlot_read hf.stk hl7, invSlot_read hf.stk hr7, invSlot_read hf.stk hd7, invSlot_write hf.stk hd1 hd7,
       hslots lhs hl7 hll, hslots rhs hr7 hlr', hdisjL, hdisjR, hdisjD⟩
    have ⟨hfT, hslT⟩ := rebuildInvSlot (subDepth := 64) hd1 hd7 (by decide) hf hslots hrun.walk
      (by rw [hex.sp]; bv_omega) hex.callee hex.res hex.memFrame
    exact ⟨n, t, hrun, hAtT, hfT, hslT⟩
  -- 4. Discharge InvMulOutCalleeContract (subDepth = 64, writing rPtr)
  have hmulOutCallee : InvMulOutCalleeContract E (Gen.CtFeMulBlocks.pcAt baseMul 0) (Gen.CtFeInvWalk.pcAt baseInv 123)
      rPtr aPtr sp1 s₀ := by
    intro lhsVal rhsVal u hAtU ⟨hx0, hx1, hx2, hlr, hf, hfeL, hfeR⟩
    have hcalStk : CalleeFrame.StackBudget E u (sp1 - 64#64) 64 :=
      hf.stk.budget.callee (calleeDepth := 144) (ownFrame := 224) (subDepth := 64) (by decide) (by decide)
    have hdisjL : ∀ j < 32, ¬ InFoot (sp1 - 64#64) 64 (invSlotPtr aPtr sp1 4 + BitVec.ofNat 64 j) :=
      invSlot_disj_callee hf.stk hdisjAS (by decide) (by decide : 4 < 7)
    have hdisjR : ∀ j < 32, ¬ InFoot (sp1 - 64#64) 64 (aPtr + BitVec.ofNat 64 j) :=
      invSlot_disj_callee hf.stk hdisjAS (by decide) (by decide : 0 < 7)
    have hmul := ct_fe_mul_linked E good hdet baseMul baseNorm (Gen.CtFeInvWalk.pcAt baseInv 123)
      rPtr (invSlotPtr aPtr sp1 4) aPtr (sp1 - 64#64) lhsVal rhsVal blMulW blMulImm u hlr
      hcodeMul hcodeNorm hblMul hretMul127Low hret123Mem hret123Low hdisjRS64
    have hspEq : u.regs.SP_EL0 = sp1 - 64#64 + 64#64 := by rw [hf.sp]; bv_omega
    obtain ⟨n, t, hrun, hAtT, hex⟩ := hmul u hAtU
      ⟨rfl, hx0, hx1, hx2, hspEq, hcalStk,
       invSlot_read hf.stk (by decide : 4 < 7), hf.stk.aRead, hf.stk.rRead, hf.stk.rWrite,
       hfeL, hfeR, hdisjL, hdisjR, hdisjRS64⟩
    have hown := hf.stk.own
    have hsaved : ∀ off, 192 ≤ off → off + 8 ≤ 224 → ∀ j < 8,
        el0ReadByte? t (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        el0ReadByte? u (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro off h192 h224 j hj
      have hnotR : ¬ InFoot rPtr 32 (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
        have heq : sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j = sp1 - 144#64 + BitVec.ofNat 64 (144 + off + j) := by
          have h1 : sp1 = sp1 - 144#64 + 144#64 := by bv_omega
          rw [add_ofNat_assoc sp1 off j]; conv => lhs; rw [h1]
          rw [add_ofNat_assoc (sp1 - 144#64) 144 (off + j)]
          congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        rw [heq]; exact hdisjRS (144 + off + j) (by omega)
      exact hex.memFrame _ (by rw [add_ofNat_assoc]; exact low_offset hown.low (by omega)) hnotR
        (by rw [add_ofNat_assoc]; exact CalleeFrame.own_disj_callee (calleeDepth := 144) (ownFrame := 224) (subDepth := 64) hf.stk.budget (by decide) (by omega))
    exact ⟨n, t, hrun, hAtT, {
      x19 := (hex.callee 19 (by decide) (by decide)).trans hf.x19
      x20 := (hex.callee 20 (by decide) (by decide)).trans hf.x20
      x29 := (hex.callee 29 (by decide) (by decide)).trans hf.x29
      sp := by rw [hex.sp]; bv_omega
      callee := fun reg hreg h21 h29 => (hex.callee reg hreg (by omega)).trans (hf.callee reg hreg h21 h29)
      w29 := word64At_of_memEq (hsaved 192 (by decide) (by decide)) hf.w29
      w30 := word64At_of_memEq (hsaved 200 (by decide) (by decide)) hf.w30
      w20 := word64At_of_memEq (hsaved 208 (by decide) (by decide)) hf.w20
      w19 := word64At_of_memEq (hsaved 216 (by decide) (by decide)) hf.w19
      stk := hf.stk.carry hrun.walk
      memFrame := fun q hlo hnotR hnotS =>
        (hex.memFrame q hlo hnotR (CalleeFrame.outside_disj_callee (calleeDepth := 144) (ownFrame := 224) (subDepth := 64) (by decide) hnotS)).trans
          (hf.memFrame q hlo hnotR hnotS)
    }, hex.res⟩
  exact ct_fe_inv_contract E good hdet baseInv
    (Gen.CtFeSqrWalk.pcAt baseSqr 0) (Gen.CtFeSqrNRegion.pcAt baseSqrN 0) (Gen.CtFeMulBlocks.pcAt baseMul 0)
    hlinks rPtr aPtr sp1 a s₀ haLow hrLow hdisjAS
    hsqrCallee hsqrNCallee hmulSlotCallee hmulOutCallee

/-- Extend the linked inversion walk by one return to the caller. -/
theorem ct_fe_inv_linked
    (E : Env) (good : E.Safe) (hdet : CodeDet E)
    (baseInv baseSqrN baseSqr baseMul baseNorm retPC rPtr aPtr sp1 : BitVec 64)
    (a : Limbs4)
    (blSnW : BitVec 32) (blSnImm : BitVec 26)
    (blSqrW : BitVec 32) (blSqrImm : BitVec 26)
    (blMulW : BitVec 32) (blMulImm : BitVec 26) (s₀ : State)
    (hlr0 : s₀.regs.gpr[30] = retPC)
    (hlinks : InvLinks E baseInv (Gen.CtFeSqrWalk.pcAt baseSqr 0) (Gen.CtFeSqrNRegion.pcAt baseSqrN 0) (Gen.CtFeMulBlocks.pcAt baseMul 0))
    (hcodeSqrN : ∀ i < Gen.CtFeSqrN.count, i ≠ 13 → E.code (Gen.CtFeSqrNRegion.pcAt baseSqrN i) (Gen.CtFeSqrN.words i))
    (hcodeSqr : ∀ i < Gen.CtFeSqr.count, i ≠ 3 → E.code (Gen.CtFeSqrWalk.pcAt baseSqr i) (Gen.CtFeSqr.words i))
    (hcodeMul : Gen.CtFeMulBlocks.CodeAt E baseMul ∧
      E.code (Gen.CtFeMulBlocks.pcAt baseMul (Gen.CtFeMul.count - 1)) CalleeFrame.retX30Word)
    (hcodeNorm : ∀ i < Gen.CtFeNorm.count, E.code (Gen.CtFeNormWalk.pcAt baseNorm i) (Gen.CtFeNorm.words i))
    (hblSn : CalleeFrame.BlSite E (Gen.CtFeSqrNRegion.pcAt baseSqrN 13) (Gen.CtFeSqrWalk.pcAt baseSqr 0) blSnW blSnImm)
    (hblSqr : CalleeFrame.BlSite E (Gen.CtFeSqrWalk.pcAt baseSqr 3) (Gen.CtFeMulBlocks.pcAt baseMul 0) blSqrW blSqrImm)
    (hblMul : CalleeFrame.BlSite E (Gen.CtFeMulBlocks.pcAt baseMul 126) (Gen.CtFeNormWalk.pcAt baseNorm 0) blMulW blMulImm)
    (hbaseSnLow : (baseSqrN + Gen.CtFeSqrN.entry).toNat + 4 * Gen.CtFeSqrN.count ≤ 2 ^ 55)
    (hretSn14Low : (Gen.CtFeSqrNRegion.pcAt baseSqrN 14).toNat < 2 ^ 55)
    (hretSqr4Low : (Gen.CtFeSqrWalk.pcAt baseSqr 4).toNat < 2 ^ 55)
    (hretMul127Low : (Gen.CtFeMulBlocks.pcAt baseMul 127).toNat < 2 ^ 55)
    (hretMem : ∃ rw, E.code retPC rw) (hretLow : retPC.toNat < 2 ^ 55)
    (haLow : aPtr.toNat + 32 ≤ 2 ^ 55) (hrLow : rPtr.toNat + 32 ≤ 2 ^ 55)
    (hdisjAS : ∀ j < 32, ¬ InFoot (sp1 - 144#64) 368 (aPtr + BitVec.ofNat 64 j))
    (hdisjRS : ∀ j < 368, ¬ InFoot rPtr 32 (sp1 - 144#64 + BitVec.ofNat 64 j)) :
    Contract E (Gen.CtFeInvWalk.pcAt baseInv 0) retPC
      (InvPre E rPtr aPtr sp1 a s₀)
      (InvPost E rPtr aPtr sp1 a s₀) := by
  have hretSite : CalleeFrame.RetSite E (Gen.CtFeInvWalk.pcAt baseInv (Gen.CtFeInv.count - 1)) retPC :=
    ⟨by rw [← show Gen.CtFeInv.words 126 = CalleeFrame.retX30Word by decide +kernel]; exact hlinks.code 126 (by decide) (by decide), hretMem, hretLow⟩
  have hbody := ct_fe_inv_linked_body E good hdet baseInv baseSqrN baseSqr baseMul baseNorm
    rPtr aPtr sp1 a blSnW blSnImm blSqrW blSqrImm blMulW blMulImm s₀ hlinks
    hcodeSqrN hcodeSqr hcodeMul hcodeNorm hblSn hblSqr hblMul hbaseSnLow
    hretSn14Low hretSqr4Low hretMul127Low haLow hrLow hdisjAS hdisjRS
  refine CalleeFrame.compose_ret good hdet hbody hretSite
    (fun s ⟨_, hcal, _, _, _⟩ => (hcal 30 (by decide) (by decide)).trans hlr0)
    (fun s t ⟨hsp, hcal, hstk, hfe, hmem⟩ hrp hw =>
      ⟨hrp.sp.trans hsp, fun reg hreg h19 => hrp.gpr.symm ▸ hcal reg hreg h19,
       hstk.carry hw, feMemAt_of_ret hrLow hrp hfe,
       fun q hlo hnotR hnotS => by rw [hrp.frame q, el0ReadByte_seeReset, hmem q hlo hnotR hnotS]⟩)

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
