/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HN
public import CertiFFI.Card.Rules.Release.Export.CardRegArm
public import CertiFFI.Card.Rules.Release.Export.CardBranchArm
public import CertiFFI.Card.Rules.Release.Export.KitL1Arm
public import CertiFFI.Card.Rules.Release.Export.LineCert.Progress
/-!
# `Release.TwoRun.CalleeSummary.Push.Arm`: every push word runs (D2309 C1)

`harmAll`: the `harm` obligation of `TraceRun.trace_user_run` for push. At each step `k < 19`,
from `S3HypFullG` and `Site k`, the word's form runs (`FormRunOkAt`): `CardRegArm.regArm` for the
seven register forms (the `Alu` shapes), `KitBranch.bcondArm` for the two `B.cond`s, and the
LineCert arms for the stores, loads, `STP`, the two `LDP`s and `RET`. `hcanon` (the inventory is the
canonical one) is the kit's instance-level hypothesis, `fun _ _ h => h` at the canonical instance.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false


section HM
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

omit hCL hP hClean hDraws in
theorem arm_2 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 2 u) : CardCycle.FormRunOkAt real invF u (words 2) :=
  CardRegArm.regArm I hI hcanon _
    IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl u (words 2)
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false movX29)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false movX29)
    movX29 encode_movX29
    (SvebM1b.btiCases_shape _ _ _ movX29 _ _ _ (KitL1.addSubImm_prog false false movX29) real)
    (KitL1.addSubImm_hWel false false movX29)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_4 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 4 u) : CardCycle.FormRunOkAt real invF u (words 4) :=
  CardRegArm.regArm I hI hcanon _
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl u (words 4)
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands movW19))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands movW19))
    movW19 encode_movW19
    (SvebM1b.btiCases_shape _ _ _ movW19 _ _ _ (movW19_prog) real)
    (KitL1.logical_hWel .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands movW19))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_5 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 5 u) : CardCycle.FormRunOkAt real invF u (words 5) :=
  CardRegArm.regArm I hI hcanon _
    IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl u (words 5)
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false addX8)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false addX8)
    addX8 encode_addX8
    (SvebM1b.btiCases_shape _ _ _ addX8 _ _ _ (KitL1.addSubImm_prog false false addX8) real)
    (KitL1.addSubImm_hWel false false addX8)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_6 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 6 u) : CardCycle.FormRunOkAt real invF u (words 6) :=
  CardRegArm.regArm I hI hcanon _
    IsaWitness.Forms.Impl.Forms.AddSubShift.Subs.data rfl u (words 6)
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult true true cmpX8X9)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.resultFootprint true cmpX8X9)
    cmpX8X9 encode_cmpX8X9
    (SvebM1b.btiCases_shape _ _ _ cmpX8X9 _ _ _ (cmpX8X9_prog) real)
    (KitL1.addSub_hWel true true cmpX8X9)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_9 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 9 u) : CardCycle.FormRunOkAt real invF u (words 9) :=
  CardRegArm.regArm I hI hcanon _
    IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl u (words 9)
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true cmpW8)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true cmpW8)
    cmpW8 encode_cmpW8
    (SvebM1b.btiCases_shape _ _ _ cmpW8 _ _ _ (subsImm_prog cmpW8) real)
    (KitL1.addSubImm_hWel true true cmpW8)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_12 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 12 u) : CardCycle.FormRunOkAt real invF u (words 12) :=
  CardRegArm.regArm I hI hcanon _
    IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data rfl u (words 12)
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false addX9)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.resultFootprint false addX9)
    addX9 encode_addX9
    (SvebM1b.btiCases_shape _ _ _ addX9 _ _ _ (addX9_prog) real)
    (KitL1.addSub_hWel false false addX9)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_13 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 13 u) : CardCycle.FormRunOkAt real invF u (words 13) :=
  CardRegArm.regArm I hI hcanon _
    IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl u (words 13)
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false addX8)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false addX8)
    addX8 encode_addX8
    (SvebM1b.btiCases_shape _ _ _ addX8 _ _ _ (KitL1.addSubImm_prog false false addX8) real)
    (KitL1.addSubImm_hWel false false addX8)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_0 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 0 u) : CardCycle.FormRunOkAt real invF u (words 0) := by
  exact LineCert.armStpPre (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 0) (by decide +kernel) xStp enc_0
    (by decide) (by decide +kernel) hs

omit hCL hP hClean hDraws in
theorem arm_1 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 1 u) : CardCycle.FormRunOkAt real invF u (words 1) := by
  obtain ⟨ks, hc⟩ := cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 1) _ rfl (by decide +kernel) _ _ ks hc xStrX19
    enc_1 64 31#5 19#5 16#64 prog_1 hs

omit hCL hP hClean hDraws in
theorem arm_14 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 14 u) : CardCycle.FormRunOkAt real invF u (words 14) := by
  obtain ⟨ks, hc⟩ := cases_strb
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 14) _ rfl (by decide +kernel) _ _ ks hc xStrb
    enc_21 8 9#5 19#5 24#64 prog_21 hs

omit hCL hP hClean hDraws in
theorem arm_15 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 15 u) : CardCycle.FormRunOkAt real invF u (words 15) := by
  obtain ⟨ks, hc⟩ := cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 15) _ rfl (by decide +kernel) _ _ ks hc xStrX8
    enc_22 64 0#5 8#5 8#64 prog_22 hs

omit hCL hP hClean hDraws in
theorem arm_8 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 8 u) : CardCycle.FormRunOkAt real invF u (words 8) := by
  obtain ⟨ks, hc⟩ := cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 8) _ rfl (by decide +kernel) _ _ ks hc xLdrW8
    enc_13 32 32 false 0#5 8#5 0#64 prog_13 hs.1

omit hCL hP hClean hDraws in
theorem arm_11 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 11 u) : CardCycle.FormRunOkAt real invF u (words 11) := by
  obtain ⟨ks, hc⟩ := cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 11) _ rfl (by decide +kernel) _ _ ks hc xLdrX8
    enc_18 64 64 false 0#5 8#5 8#64 prog_18 hs.1

omit hCL hP hClean hDraws in
theorem arm_16 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 16 u) : CardCycle.FormRunOkAt real invF u (words 16) := by
  obtain ⟨ks, hc⟩ := cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 16) _ rfl (by decide +kernel) _ _ ks hc xLdrX19
    enc_23 64 64 false 31#5 19#5 16#64 prog_23 hs.1

omit hCL hP hClean hDraws in
theorem arm_3 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 3 u) : CardCycle.FormRunOkAt real invF u (words 3) := by
  exact LineCert.armLdpB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 3) (by decide +kernel) xLdp enc_3 (by decide)
    (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_17 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 17 u) : CardCycle.FormRunOkAt real invF u (words 17) := by
  exact LineCert.armLdpPost (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 17) (by decide +kernel) xLdpPost enc_24
    (by decide) (by decide +kernel) (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_7 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 7 u) : CardCycle.FormRunOkAt real invF u (words 7) := by
  exact KitBranch.bcondArm I hI hcanon hS4 H (words 7) (by decide +kernel) xBls enc_7
    (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_10 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 10 u) : CardCycle.FormRunOkAt real invF u (words 10) := by
  exact KitBranch.bcondArm I hI hcanon hS4 H (words 10) (by decide +kernel) xBeq enc_15
    (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_18 (_hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 18 u) : CardCycle.FormRunOkAt real invF u (words 18) := by
  exact LineCert.armRet (I := I) (hI := hI) (inv := invF) H (words 18)
    (by decide +kernel) xRet enc_25 hs

omit hCL hP hClean hDraws in
/-- **Every push word runs** (`harm`). -/
theorem harmAll (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (k : Nat) (hk : k < fastLen) (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site k u) : CardCycle.FormRunOkAt real invF u (words k) := by
  match k, hk with
  | 0, _ => exact arm_0 I hI hS4 hcanon H hs
  | 1, _ => exact arm_1 I hI hS4 hcanon H hs
  | 2, _ => exact arm_2 I hI hS4 hcanon H hs
  | 3, _ => exact arm_3 I hI hS4 hcanon H hs
  | 4, _ => exact arm_4 I hI hS4 hcanon H hs
  | 5, _ => exact arm_5 I hI hS4 hcanon H hs
  | 6, _ => exact arm_6 I hI hS4 hcanon H hs
  | 7, _ => exact arm_7 I hI hS4 hcanon H hs
  | 8, _ => exact arm_8 I hI hS4 hcanon H hs
  | 9, _ => exact arm_9 I hI hS4 hcanon H hs
  | 10, _ => exact arm_10 I hI hS4 hcanon H hs
  | 11, _ => exact arm_11 I hI hS4 hcanon H hs
  | 12, _ => exact arm_12 I hI hS4 hcanon H hs
  | 13, _ => exact arm_13 I hI hS4 hcanon H hs
  | 14, _ => exact arm_14 I hI hS4 hcanon H hs
  | 15, _ => exact arm_15 I hI hS4 hcanon H hs
  | 16, _ => exact arm_16 I hI hS4 hcanon H hs
  | 17, _ => exact arm_17 I hI hS4 hcanon H hs
  | 18, _ => exact arm_18 I hI hS4 hcanon H hs
  | k + 19, hk => simp only [fastLen] at hk; omega

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
