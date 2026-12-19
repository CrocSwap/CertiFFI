/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Site
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.StaticAvoid
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.AluA
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.AluB
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.AluC
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Mem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Adrp
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Mem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Alu
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Cases
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HS
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.MemFields
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.LoadR
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsArm
public import CertiFFI.Card.Rules.Release.Export.CardRegArm
public import CertiFFI.Card.Rules.Release.Export.CardBranchArm
public import CertiFFI.Card.Rules.Release.Export.KitL1Arm
public import CertiFFI.Card.Rules.Release.Export.LineCert.Progress

/-!
# `DecRefV2.Arm`: progress arms (`FormRunOkAt`) for all 46 Local fast-path steps (D2617 K2)

Proves `harmAll`: for every `k < fastLen` (`46`), from `S3HypFullG` and `Site k u`, the word
`words k` runs normally and stays at EL0 (`CardCycle.FormRunOkAt real invF u (words k)`).
All 45 non-BL words reuse `DecRef`, `FreeObj`, `Push`, `Step.LoadR`, and `Step.MrsArm`;
step 17 (`bl mi_free`) uses `LineCert.armBl` with symbolic fields extracted from `words 17`.
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Std.Translate IsaWitness.Forms.Impl
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open Push (invF cases_ldr cases_str)
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## Symbolic Branch Field Extractors (zero tracked image literals) -/

/-- Extract `BCond.Fields` symbolically from any encoded `b.cond` word. -/
abbrev bcondFieldsOf (w : BitVec 32) : Forms.Branch.BCond.Fields :=
  ⟨w.extractLsb' 5 19, w.extractLsb' 0 4⟩

/-- Extract `CBZ.Fields` symbolically from any encoded `cbz` word. -/
abbrev cbzFieldsOf (w : BitVec 32) : Forms.Branch.CBZ.Fields :=
  ⟨w.extractLsb' 31 1, w.extractLsb' 5 19, w.extractLsb' 0 5⟩

/-- Extract `BL` 26-bit immediate symbolically from any encoded `bl` word. -/
abbrev blImmOf (w : BitVec 32) : BitVec 26 := w.extractLsb' 0 26

section Arm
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

variable (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
include hS4

/-! ## Compact Per-Class Arm Helpers -/

private theorem arm_bcond (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (k : Nat) (hcf : classifyForm (words k) = some Forms.Branch.BCond.form)
    (henc : Forms.Branch.BCond.encode (bcondFieldsOf (words k)) = words k)
    (hs : Step.siteBcond (words k) u) : CardCycle.FormRunOkAt real invF u (words k) :=
  KitBranch.bcondArm I hI hcanon hS4 H (words k) hcf (bcondFieldsOf (words k)) henc
    (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

private theorem arm_cbz (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (k : Nat) (hcf : classifyForm (words k) = some Forms.Branch.CBZ.form)
    (henc : Forms.Branch.CBZ.encode (cbzFieldsOf (words k)) = words k)
    (hs : Step.siteCbz (words k) u) : CardCycle.FormRunOkAt real invF u (words k) :=
  KitBranch.cbzArm I hI hcanon hS4 H (words k) hcf (cbzFieldsOf (words k)) henc
    (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

private theorem arm_ret {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (k : Nat) (hcf : classifyForm (words k) = some Forms.Branch.RET.form)
    (henc : Forms.Branch.RET.encode Push.xRet = words k)
    (hs : siteRet (words k) u) : CardCycle.FormRunOkAt real invF u (words k) :=
  LineCert.armRet (I := I) (hI := hI) (inv := invF) H (words k) hcf Push.xRet henc hs

private theorem arm_ubfm (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (k : Nat) (x : Forms.MaskImmediate.Fields)
    (hcf : classifyForm (words k) = some Forms.Bitfield.Ubfm.form)
    (henc : Forms.Bitfield.Ubfm.data.encode x = words k)
    {n : Nat} {wmask tmask : BitVec n} {see : Int} {ks : List Nat}
    (hshape : ∀ c ∈ Forms.Bitfield.Ubfm.data.cases,
      RegShape see ks [] (Forms.Bitfield.writeResult false true x wmask tmask)
        (Forms.Bitfield.footprint x) (c.prog real x))
    (hs : siteReg (words k) u) : CardCycle.FormRunOkAt real invF u (words k) :=
  CardRegArm.regArm I hI hcanon _ Forms.Bitfield.Ubfm.data rfl u (words k) hcf see ks []
    (Forms.Bitfield.writeResult false true x wmask tmask)
    (Forms.Bitfield.footprint x) x henc hshape
    (fun r => (KitL1.bitfield_hW false true x wmask tmask r).2.2)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

private theorem arm_orr (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (k : Nat) (x : Forms.LogicalShift.Orr.Fields)
    (hcf : classifyForm (words k) = some Forms.LogicalShift.Orr.form)
    (henc : Forms.LogicalShift.Orr.data.encode x = words k)
    (hprog : (Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        Forms.LogicalShift.Orr.operands).prog x =
      SvebM1b.regProg Forms.LogicalShift.sites
        (Forms.LogicalShift.writeResult .LogicalOp_ORR false false
          (Forms.LogicalShift.Orr.operands x))
        (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands x)))
    (hs : siteReg (words k) u) : CardCycle.FormRunOkAt real invF u (words k) :=
  CardRegArm.regArm I hI hcanon _ Forms.LogicalShift.Orr.data rfl u (words k) hcf _ _ _
    (Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (Forms.LogicalShift.Orr.operands x))
    (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands x)) x henc
    (SvebM1b.btiCases_shape _ _ _ x _ _ _ hprog real)
    (KitL1.logical_hWel .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands x))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

private theorem arm_andImm (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (k : Nat) (x : Forms.MaskImmediate.Fields)
    (hcf : classifyForm (words k) = some Forms.LogicalImm.And.form)
    (henc : Forms.LogicalImm.And.data.encode x = words k)
    (mask : BitVec 64) {see : Int} {ks : List Nat}
    (hshape : ∀ c ∈ Forms.LogicalImm.And.data.cases,
      RegShape see ks [3943]
        (Forms.LogicalImm.resultRegs .LogicalOp_AND false x.Rd x.Rn mask)
        (Forms.LogicalImm.resultFootprint false x.Rd) (c.prog real x))
    (hs : siteReg (words k) u) : CardCycle.FormRunOkAt real invF u (words k) :=
  CardRegArm.regArm I hI hcanon _ Forms.LogicalImm.And.data rfl u (words k) hcf see ks [3943]
    (Forms.LogicalImm.resultRegs .LogicalOp_AND false x.Rd x.Rn mask)
    (Forms.LogicalImm.resultFootprint false x.Rd) x henc hshape
    (KitL1.logicalImm_hWel .LogicalOp_AND false x.Rd x.Rn mask)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

private theorem arm_subsImm (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (k : Nat) (x : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields)
    (hcf : classifyForm (words k) = some Forms.AddSubImm.Subs.form)
    (henc : Forms.AddSubImm.Subs.data.encode x = words k)
    (hs : siteReg (words k) u) : CardCycle.FormRunOkAt real invF u (words k) :=
  CardRegArm.regArm I hI hcanon _ Forms.AddSubImm.Subs.data rfl u (words k) hcf _ _ _
    (Forms.AddSubImm.writeResult true true x) (Forms.AddSubImm.resultFootprint true x) x henc
    (SvebM1b.btiCases_shape _ _ _ x _ _ _ (Push.subsImm_prog x) real)
    (KitL1.addSubImm_hWel true true x)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

/-! ## Unified `harmAll` for all 46 steps -/

private theorem harmLo (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (k : Nat) (hk : k < 24) (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site k u) : CardCycle.FormRunOkAt real invF u (words k) := by
  match k, hk with
  | 0, _ =>
    exact LineCert.armStpPre (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 0)
      (by decide +kernel) DecRef.x0
      (DecRef.enc_0.trans (words_eq_decRef 0 (.inl (by decide))).symm)
      (by decide) (by decide +kernel) hs
  | 1, _ =>
    exact LineCert.armStpOff (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 1)
      (by decide +kernel) DecRef.x1
      (DecRef.enc_1.trans (words_eq_decRef 1 (.inl (by decide))).symm) (by decide) (by decide +kernel) hs
  | 2, _ =>
    exact LineCert.armStpOff (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 2)
      (by decide +kernel) DecRef.x2
      (DecRef.enc_2.trans (words_eq_decRef 2 (.inl (by decide))).symm) (by decide) (by decide +kernel) hs
  | 3, _ =>
    exact LineCert.armStpOff (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 3)
      (by decide +kernel) DecRef.x3
      (DecRef.enc_3.trans (words_eq_decRef 3 (.inl (by decide))).symm) (by decide) (by decide +kernel) hs
  | 4, _ =>
    exact CardRegArm.regArm I hI hcanon _ Forms.AddSubImm.Add.data rfl u (words 4)
      (by decide +kernel) _ _ _
      (Forms.AddSubImm.writeResult false false Push.movX29)
      (Forms.AddSubImm.resultFootprint false Push.movX29) Push.movX29
      (by rw [Push.encode_movX29]; decide)
      (SvebM1b.btiCases_shape _ _ _ Push.movX29 _ _ _ (KitL1.addSubImm_prog false false Push.movX29) real)
      (KitL1.addSubImm_hWel false false Push.movX29)
      (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H
  | 5, _ =>
    obtain ⟨ks, hc⟩ := cases_ldr
    exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 5) _
      rfl (by decide +kernel) _ _ ks hc DecRef.x5
      (DecRef.enc_5.trans (words_eq_decRef 5 (.inl (by decide))).symm)
      32 32 false 0#5 8#5 0#64 DecRef.prog_5 hs.1
  | 6, _ =>
    exact arm_subsImm I hI hS4 hcanon H 6 Push.cmpW8 (by decide +kernel)
      (by rw [Push.encode_cmpW8]; decide) hs
  | 7, _ =>
    exact arm_bcond I hI hS4 hcanon H 7 (by decide +kernel) (by decide +kernel) hs
  | 8, _ =>
    exact arm_orr I hI hS4 hcanon H 8 DecRef.movX19Z (by decide +kernel)
      (by rw [DecRef.encode_movX19Z]; decide) DecRef.movX19Z_prog hs
  | 9, _ =>
    exact CardRegArm.regArm I hI hcanon _ Forms.MoveWide.Movz.data rfl u (words 9)
      (by decide +kernel) _ _ _
      (Forms.MoveWide.writeResult .MoveWideOp_Z DecRef.movzW21)
      (Forms.MoveWide.footprint DecRef.movzW21) DecRef.movzW21
      (by rw [DecRef.encode_movzW21]; decide)
      (SvebM1b.btiCases_shape _ _ _ DecRef.movzW21 _ _ _ DecRef.movzW21_prog real)
      (KitL1.moveWide_hWel .MoveWideOp_Z DecRef.movzW21)
      (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H
  | 10, _ =>
    obtain ⟨ks, hc⟩ := cases_ldr
    exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 10) _
      rfl (by decide +kernel) _ _ ks hc DecRef.x10
      (DecRef.enc_10.trans (words_eq_decRef 10 (.inl (by decide))).symm)
      32 32 false 0#5 8#5 4#64 DecRef.prog_10 hs.1
  | 11, _ =>
    exact arm_ubfm I hI hS4 hcanon H 11 DecRef.lsrW9 (by decide +kernel)
      (by rw [DecRef.encode_lsrW9]; decide) (guardedCases_shape _ _ _ _ DecRef.lsrW9 (by decide +kernel) _ _ _ DecRef.lsrW9_prog real) hs
  | 12, _ =>
    exact arm_subsImm I hI hS4 hcanon H 12 DecRef.cmpW9 (by decide +kernel)
      (by rw [DecRef.encode_cmpW9]; decide) hs
  | 13, _ =>
    exact arm_bcond I hI hS4 hcanon H 13 (by decide +kernel) (by decide +kernel) hs
  | 14, _ =>
    exact arm_ubfm I hI hS4 hcanon H 14 DecRef.lsrX8 (by decide +kernel)
      (by rw [DecRef.encode_lsrX8]; decide) (guardedCases_shape _ _ _ _ DecRef.lsrX8 (by decide +kernel) _ _ _ DecRef.lsrX8_prog real) hs
  | 15, _ =>
    exact arm_andImm I hI hS4 hcanon H 15 DecRef.andX22 (by decide +kernel)
      (by rw [DecRef.encode_andX22]; decide) _ (guardedCases_shape _ _ _ _ DecRef.andX22 (by decide +kernel) _ _ _ DecRef.andX22_prog real) hs
  | 16, _ =>
    exact arm_cbz I hI hS4 hcanon H 16 (by decide +kernel) (by decide +kernel) hs
  | 17, _ =>
    exact LineCert.armBl (I := I) (hI := hI) (inv := invF) hS4 H (words 17)
      (by decide +kernel) (blImmOf (words 17)) (by decide +kernel) hs
  | 18, _ =>
    exact CardRegArm.regArm I hI hcanon _ Forms.AddressRelative.Adrp.data rfl u (words 18)
      (by decide +kernel) _ _ _
      (KitL1.addrRelW true FreeObj.adrpX8O)
      (IsaWitness.Forms.Impl.GprResult.footprint FreeObj.adrpX8O.Rd) FreeObj.adrpX8
      (by rw [FreeObj.encode_adrpX8]; decide)
      (SvebM1b.btiCases_shape _ _ _ FreeObj.adrpX8 _ _ _
        (KitL1.addrRel_prog true Forms.AddressRelative.Adrp.operands FreeObj.adrpX8) real)
      (KitL1.addrRel_hWel true FreeObj.adrpX8O)
      (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H
  | 19, _ =>
    exact arm_ubfm I hI hS4 hcanon H 19 DecRef.lsrX9 (by decide +kernel)
      (by rw [DecRef.encode_lsrX9]; decide) (guardedCases_shape _ _ _ _ DecRef.lsrX9 (by decide +kernel) _ _ _ DecRef.lsrX9_prog real) hs
  | 20, _ =>
    exact arm_ubfm I hI hS4 hcanon H 20 DecRef.ubfxX10 (by decide +kernel)
      (by rw [DecRef.encode_ubfxX10]; decide) (guardedCases_shape _ _ _ _ DecRef.ubfxX10 (by decide +kernel) _ _ _ DecRef.ubfxX10_prog real) hs
  | 21, _ =>
    obtain ⟨ks, hc⟩ := cases_ldr
    exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 21) _
      rfl (by decide +kernel) _ _ ks hc FreeObj.x12
      (FreeObj.enc_12.trans (words_eq_freeObj 3 (by decide)).symm)
      64 64 false 8#5 8#5 (mapSlot - mapPage) FreeObj.prog_12 hs.1
  | 22, _ =>
    exact arm_orr I hI hS4 hcanon H 22 DecRef.movX1 (by decide +kernel)
      (by rw [DecRef.encode_movX1]; decide) DecRef.movX1_prog hs
  | 23, _ =>
    exact arm_andImm I hI hS4 hcanon H 23 DecRef.andX9 (by decide +kernel)
      (by rw [DecRef.encode_andX9]; decide) _ (guardedCases_shape _ _ _ _ DecRef.andX9 (by decide +kernel) _ _ _ DecRef.andX9_prog real) hs
  | k + 24, hk => omega

private theorem harmHi (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (k : Nat) (h1 : 24 ≤ k) (hk : k < fastLen) (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site k u) : CardCycle.FormRunOkAt real invF u (words k) := by
  match k, h1, hk with
  | 24, _, _ =>
    exact Step.armLoadR (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 24)
      Forms.LoadStore.LdrReg.data rfl (by decide +kernel) _ _ _ _ Step.ldrReg_cases
      ⟨1#1, 9#5, 3#3, 0#1, 8#5, 8#5⟩ (by decide +kernel)
      64 64 false 8#5 8#5 9#5 (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 0
      (Step.ldrReg_D 0#1 9#5 8#5 8#5) (by decide) hs.1
  | 25, _, _ =>
    exact Step.armLoadR (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 25)
      Forms.LoadStore.LdrReg.data rfl (by decide +kernel) _ _ _ _ Step.ldrReg_cases
      ⟨1#1, 10#5, 3#3, 1#1, 8#5, 0#5⟩ (by decide +kernel)
      64 64 false 8#5 0#5 10#5 (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 3
      (Step.ldrReg_D 1#1 10#5 8#5 0#5) (by decide) hs.1
  | 26, _, _ =>
    exact arm_cbz I hI hS4 hcanon H 26 (by decide +kernel) (by decide +kernel) hs
  | 27, _, _ =>
    obtain ⟨ks, hc⟩ := cases_ldr
    exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 27) _
      rfl (by decide +kernel) _ _ ks hc FreeObj.x18
      (FreeObj.enc_18.trans (words_eq_freeObj 9 (by decide)).symm)
      64 64 false 0#5 8#5 0#64 FreeObj.prog_18 hs.1
  | 28, _, _ =>
    exact Step.mrsTpidr_arm I hI hS4 H (words 28) (by decide +kernel) 9#5 (by decide +kernel)
      (fun s0 hr s' hs' => hs.1 _ s0 hr s' hs') hs.2
  | 29, _, _ =>
    exact CardRegArm.regArm I hI hcanon _ Forms.AddSubShift.Subs.data rfl u (words 29)
      (by decide +kernel) _ _ _
      (Forms.AddSubShift.writeResult true true Push.cmpX8X9)
      (Forms.AddSubShift.resultFootprint true Push.cmpX8X9) Push.cmpX8X9
      (by rw [Push.encode_cmpX8X9]; decide)
      (SvebM1b.btiCases_shape _ _ _ Push.cmpX8X9 _ _ _ Push.cmpX8X9_prog real)
      (KitL1.addSub_hWel true true Push.cmpX8X9)
      (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H
  | 30, _, _ =>
    exact arm_bcond I hI hS4 hcanon H 30 (by decide +kernel) (by decide +kernel) hs
  | 31, _, _ =>
    obtain ⟨ks, hc⟩ := cases_ldr
    exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 31) _
      rfl (by decide +kernel) _ _ ks hc FreeObj.x22
      (FreeObj.enc_22.trans (words_eq_freeObj 13 (by decide)).symm)
      64 64 false 0#5 8#5 24#64 FreeObj.prog_22 hs.1
  | 32, _, _ =>
    obtain ⟨ks, hc⟩ := cases_ldr
    exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 32) _
      rfl (by decide +kernel) _ _ ks hc FreeObj.x23
      (FreeObj.enc_23.trans (words_eq_freeObj 14 (by decide)).symm)
      32 32 false 0#5 9#5 16#64 FreeObj.prog_23 hs.1
  | 33, _, _ =>
    obtain ⟨ks, hc⟩ := cases_str
    exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 33) _
      rfl (by decide +kernel) _ _ ks hc FreeObj.x24
      (FreeObj.enc_24.trans (words_eq_freeObj 15 (by decide)).symm)
      64 0#5 1#5 24#64 FreeObj.prog_24 hs
  | 34, _, _ =>
    obtain ⟨ks, hc⟩ := cases_str
    exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 34) _
      rfl (by decide +kernel) _ _ ks hc FreeObj.x25
      (FreeObj.enc_25.trans (words_eq_freeObj 16 (by decide)).symm)
      64 1#5 8#5 0#64 FreeObj.prog_25 hs
  | 35, _, _ =>
    exact arm_subsImm I hI hS4 hcanon H 35 DecRef.subsW8 (by decide +kernel)
      (by rw [DecRef.encode_subsW8]; decide) hs
  | 36, _, _ =>
    obtain ⟨ks, hc⟩ := cases_str
    exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 36) _
      rfl (by decide +kernel) _ _ ks hc FreeObj.x27
      (FreeObj.enc_27.trans (words_eq_freeObj 18 (by decide)).symm)
      32 0#5 8#5 16#64 FreeObj.prog_27 hs
  | 37, _, _ =>
    exact arm_bcond I hI hS4 hcanon H 37 (by decide +kernel) (by decide +kernel) hs
  | 38, _, _ =>
    exact arm_ret I hI hS4 H 38 (by decide +kernel) (by decide +kernel) hs
  | 39, _, _ =>
    exact arm_orr I hI hS4 hcanon H 39 DecRef.movX0 (by decide +kernel)
      (by rw [DecRef.encode_movX0]; decide) DecRef.movX0_prog hs
  | 40, _, _ =>
    exact arm_cbz I hI hS4 hcanon H 40 (by decide +kernel) (by decide +kernel) hs
  | 41, _, _ =>
    exact LineCert.armLdpB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 41)
      (by decide +kernel) DecRef.x41
      (DecRef.enc_41.trans (words_eq_decRef 41 (.inr ⟨by decide, by decide⟩)).symm)
      (by decide) (by decide +kernel) _ _ hs
  | 42, _, _ =>
    exact LineCert.armLdpB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 42)
      (by decide +kernel) DecRef.x42
      (DecRef.enc_42.trans (words_eq_decRef 42 (.inr ⟨by decide, by decide⟩)).symm)
      (by decide) (by decide +kernel) _ _ hs
  | 43, _, _ =>
    exact LineCert.armLdpB (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 43)
      (by decide +kernel) DecRef.x43
      (DecRef.enc_43.trans (words_eq_decRef 43 (.inr ⟨by decide, by decide⟩)).symm)
      (by decide) (by decide +kernel) _ _ hs
  | 44, _, _ =>
    exact LineCert.armLdpPost (I := I) (hI := hI) (inv := invF) (hS4 := hS4) hcanon H (words 44)
      (by decide +kernel) DecRef.x44
      (DecRef.enc_44.trans (words_eq_decRef 44 (.inr ⟨by decide, by decide⟩)).symm)
      (by decide) (by decide +kernel) (by decide +kernel) _ _ hs
  | 45, _, _ =>
    exact arm_ret I hI hS4 H 45 (by decide +kernel) (by decide +kernel) hs
  | k + 46, _, hk => simp only [fastLen] at hk; omega
  | 0, h1, _ | 1, h1, _ | 2, h1, _ | 3, h1, _ | 4, h1, _ | 5, h1, _ | 6, h1, _ | 7, h1, _
  | 8, h1, _ | 9, h1, _ | 10, h1, _ | 11, h1, _ | 12, h1, _ | 13, h1, _ | 14, h1, _ | 15, h1, _
  | 16, h1, _ | 17, h1, _ | 18, h1, _ | 19, h1, _ | 20, h1, _ | 21, h1, _ | 22, h1, _ | 23, h1, _ => omega

/-- **Every `DecRefV2` Local fast-path word runs** (`harm` for `TraceRun.trace_user_run`). -/
theorem harmAll (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (k : Nat) (hk : k < fastLen) (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site k u) : CardCycle.FormRunOkAt real invF u (words k) := by
  rcases Nat.lt_or_ge k 24 with h | h
  · exact harmLo I hI hS4 hcanon k h u c0 acc H hs
  · exact harmHi I hI hS4 hcanon k h hk u c0 acc H hs

end Arm
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
