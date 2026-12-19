/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.AluA
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.AluB
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.AluC
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Adrp
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Alu
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Flags
public import IsaWitness.ModelIface.Arch.Export.KitL1BitsM
public import IsaWitness.ModelIface.Arch.Export.KitL1BitsM32
public import CertiFFI.Card.Rules.Release.Export.KitL1Bitfield
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

/-!
# `DecRefV2.AluKeep`: `Step.regKeep` user frames & flag/value lemmas for `DecRefV2` ALU steps (D2617 K2)

Supplies the `(vlow ∧ ExtraKept)` `Step.regKeep` frames for the 13 ALU instructions from
`DecRef.Alu{A,B,C}` and `FreeObj.Adrp`, plus exact flag lemmas for `cmp w9, #60` (step 12),
`cmp x8, x9` (step 29), and `subs w8, w9, #1` (step 35).
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Forms.Impl
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## Flag & Value Lemmas -/

private theorem subs32_hi_false (x y : BitVec 32) (h : x.toNat ≤ y.toNat) :
    let fl := (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2
    (Sail.BitVec.extractLsb fl 1 1 == 1#1 && !(Sail.BitVec.extractLsb fl 2 2 == 1#1)) = false := by
  dsimp only
  rw [IsaWitness.ModelIface.KitL1BitsM.awc32_snd, Push.flag_c, Push.flag_z]
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · have hy := y.isLt
    have e : ((x + ~~~y + (1#1).setWidth 32).toNat : Int) =
        (x.toNat : Int) + (~~~y).toNat + (1#1).toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    simp only [e, ↓reduceIte]
    rfl
  · have hxy : x = y := BitVec.eq_of_toNat_eq heq
    subst hxy
    have h0 : x + ~~~x + (1#1).setWidth 32 = 0#32 := by bv_omega
    have hz : (if ArmFull.Functions.IsZero (x + ~~~x + (1#1).setWidth 32) = true
        then 1#1 else 0#1) = 1#1 := by
      rw [h0]; rfl
    rw [hz]
    simp only [beq_self_eq_true, Bool.not_true, Bool.and_false]

/-- `cmp w9, #60` with `W9 ≤ 60`: `b.hi` (`cond = 8#4`: `C = 1 ∧ Z = 0`) does NOT hold. -/
theorem cmpW9_hi_false (u : UserRegs) {x : BitVec 32} (hx : x.toNat ≤ 60)
    (h9 : u.gpr 9 = x.setWidth 64) :
    let fl := (KitL1.addSubImmU true DecRef.cmpW9 u).2
    (Sail.BitVec.extractLsb fl 1 1 == 1#1 && !(Sail.BitVec.extractLsb fl 2 2 == 1#1)) = false := by
  have hsub : (KitL1.addSubImmU true DecRef.cmpW9 u).2 =
      (ArmFull.Functions.AddWithCarry x (~~~60#32) 1#1).2 := by
    simp only [KitL1.addSubImmU, KitL1.op64U, DecRef.cmpW9,
      IsaWitness.Forms.Impl.Forms.AddSubImm.immOf32,
      IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
      IsaWitness.Forms.Impl.Forms.AddSubImm.cin,
      show (0#1 = 1#1) = False by decide,
      show (9#5).toNat < 31 by decide,
      ↓reduceIte, ↓reduceDIte]
    have h9' : u.gpr ⟨(9#5).toNat, by decide⟩ = x.setWidth 64 := h9
    rw [h9', BitVec.setWidth_setWidth_of_le x (by decide : 32 ≤ 64), BitVec.setWidth_eq,
      show Sail.BitVec.zeroExtend (60#12) 32 = 60#32 from rfl]
  dsimp only
  rw [hsub]
  exact subs32_hi_false x 60#32 hx

/-- `subs w8, w9, #1` with `2 ≤ W9`: value is `(x - 1).setWidth 64` and `Z = 0` (`b.eq` false). -/
theorem subsW8_val_and_z (u : UserRegs) {x : BitVec 32} (hx : 2 ≤ x.toNat)
    (h9 : u.gpr 9 = x.setWidth 64) :
    (KitL1.addSubImmU true DecRef.subsW8 u).1 = (x - 1#32).setWidth 64 ∧
    Sail.BitVec.extractLsb (KitL1.addSubImmU true DecRef.subsW8 u).2 2 2 = 0#1 := by
  have hsub : KitL1.addSubImmU true DecRef.subsW8 u =
      (Sail.BitVec.zeroExtend (ArmFull.Functions.AddWithCarry x (~~~1#32) 1#1).1 64,
       (ArmFull.Functions.AddWithCarry x (~~~1#32) 1#1).2) := by
    simp only [KitL1.addSubImmU, KitL1.op64U, DecRef.subsW8,
      IsaWitness.Forms.Impl.Forms.AddSubImm.immOf32,
      IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
      IsaWitness.Forms.Impl.Forms.AddSubImm.cin,
      show (0#1 = 1#1) = False by decide,
      show (9#5).toNat < 31 by decide,
      ↓reduceIte, ↓reduceDIte]
    have h9' : u.gpr ⟨(9#5).toNat, by decide⟩ = x.setWidth 64 := h9
    rw [h9', BitVec.setWidth_setWidth_of_le x (by decide : 32 ≤ 64), BitVec.setWidth_eq,
      show Sail.BitVec.zeroExtend (1#12) 32 = 1#32 from rfl]
  rw [hsub]
  constructor
  · rw [IsaWitness.ModelIface.KitL1BitsM.awc32]
    have h1 : x + ~~~1#32 + (1#1).setWidth 32 = x - 1#32 := by bv_omega
    rw [h1]
    rfl
  · rw [IsaWitness.ModelIface.KitL1BitsM.awc32_snd, Push.flag_z]
    have hnz : x + ~~~1#32 + (1#1).setWidth 32 ≠ 0#32 := by bv_omega
    have hisz : ArmFull.Functions.IsZero (x + ~~~1#32 + (1#1).setWidth 32) = false := by
      change (x + ~~~1#32 + (1#1).setWidth 32 == 0#32) = false
      exact beq_false_of_ne hnz
    rw [hisz]
    rfl

/-- `cmp x8, x9` with `X8 = X9`: `Z = 1` (so `b.ne` is false). -/
theorem cmpX8X9_eq_z (g : Vector (BitVec 64) 31) (h : g[8] = g[9]) :
    Sail.BitVec.extractLsb
      (IsaWitness.Forms.Impl.Forms.AddSubShift.result true true Push.cmpX8X9 (KitL1.onGpr g)).2 2 2 = 1#1 := by
  have hfl : (IsaWitness.Forms.Impl.Forms.AddSubShift.result true true Push.cmpX8X9 (KitL1.onGpr g)).2 =
      (ArmFull.Functions.AddWithCarry g[8] (~~~g[9]) 1#1).2 := by
    simp [IsaWitness.Forms.Impl.Forms.AddSubShift.result, Push.cmpX8X9, KitL1.rd64_G, KitL1.rd64G,
      KitL1.onGpr, IsaWitness.Forms.Impl.Forms.AddSubShift.decShift,
      IsaWitness.Forms.Impl.Forms.AddSubShift.shiftV,
      IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
      IsaWitness.Forms.Impl.Forms.AddSubImm.cin]
    rw [show g[9] <<< (0 : Int) = g[9] from BitVec.shiftLeft_zero g[9]]
  rw [hfl, h]
  exact Push.subs_eq g[9]

section Keep
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  {real : Type} [SailReal real] [SailReal.Laws real]
  (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop)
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
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

abbrev KeepOut (s t : State) : Prop :=
  (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    ExtraKept s.regs t.regs

theorem cmpW9Keep (k : Nat) (hwk : words k = Forms.AddSubImm.Subs.data.encode DecRef.cmpW9)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _ Forms.AddSubImm.Subs.data rfl
    (by rw [hwk, DecRef.encode_cmpW9]; decide +kernel) _ _ _
    (Forms.AddSubImm.writeResult true true DecRef.cmpW9) (Forms.AddSubImm.resultFootprint true DecRef.cmpW9)
    DecRef.cmpW9 hwk.symm
    (btiCases_shape _ _ _ DecRef.cmpW9 _ _ _ (Push.subsImm_prog DecRef.cmpW9) real)
    (KitL1.addSubImm_hW true true DecRef.cmpW9) 31 (fun u => (KitL1.addSubImmU true DecRef.cmpW9 u).1)
    (KitL1.addSubImm_hWg true true DecRef.cmpW9) (fun u => (KitL1.addSubImmU true DecRef.cmpW9 u).2)
    (KitL1.addSubImm_hWf true DecRef.cmpW9) (KitL1.addSubImm_hK true true DecRef.cmpW9 (Or.inr rfl))
    (KitL1.addSubImm_hWx true true DecRef.cmpW9) hsl s t hR hcyc

theorem subsW8Keep (k : Nat) (hwk : words k = Forms.AddSubImm.Subs.data.encode DecRef.subsW8)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _ Forms.AddSubImm.Subs.data rfl
    (by rw [hwk, DecRef.encode_subsW8]; decide +kernel) _ _ _
    (Forms.AddSubImm.writeResult true true DecRef.subsW8) (Forms.AddSubImm.resultFootprint true DecRef.subsW8)
    DecRef.subsW8 hwk.symm
    (btiCases_shape _ _ _ DecRef.subsW8 _ _ _ (Push.subsImm_prog DecRef.subsW8) real)
    (KitL1.addSubImm_hW true true DecRef.subsW8) 8 (fun u => (KitL1.addSubImmU true DecRef.subsW8 u).1)
    (KitL1.addSubImm_hWg true true DecRef.subsW8) (fun u => (KitL1.addSubImmU true DecRef.subsW8 u).2)
    (KitL1.addSubImm_hWf true DecRef.subsW8) (KitL1.addSubImm_hK true true DecRef.subsW8 (Or.inl (by decide)))
    (KitL1.addSubImm_hWx true true DecRef.subsW8) hsl s t hR hcyc

private theorem orrKeep (k : Nat) (x : Forms.LogicalShift.Orr.Fields) (d : Nat)
    (_hd : (Forms.LogicalShift.Orr.operands x).Rd.toNat = d)
    (hcf : classifyForm (words k) = some Forms.LogicalShift.Orr.form)
    (hwk : words k = Forms.LogicalShift.Orr.data.encode x)
    (hprog : (Forms.LogicalShift.execSpec .LogicalOp_ORR false false Forms.LogicalShift.Orr.operands).prog x =
      regProg Forms.LogicalShift.sites
        (Forms.LogicalShift.writeResult .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands x))
        (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands x)))
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t := by
  subst _hd
  exact Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _ Forms.LogicalShift.Orr.data rfl
    hcf _ _ _
    (Forms.LogicalShift.writeResult .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands x))
    (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands x)) x hwk.symm
    (btiCases_shape _ _ _ x _ _ _ hprog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r)
    (Forms.LogicalShift.Orr.operands x).Rd.toNat
    (fun u => (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands x)
      (KitL1.onGpr (KitL1.gprVec u))).1)
    (KitL1.hWg_of_gpr _ (Forms.LogicalShift.Orr.operands x).Rd.toNat (fun g =>
        (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands x)
          (KitL1.onGpr g)).1)
      (KitL1.logical_hWgA .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands x)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands x))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r)
    (KitL1.logical_hWx .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands x))
    hsl s t hR hcyc

theorem movX19ZKeep (k : Nat) (hwk : words k = Forms.LogicalShift.Orr.data.encode DecRef.movX19Z)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  orrKeep I hI inv words Site hCL hS4 hP hClean hDraws k DecRef.movX19Z 19 rfl
    (by rw [hwk, DecRef.encode_movX19Z]; decide +kernel) hwk DecRef.movX19Z_prog hsl s t hR hcyc

theorem movX1Keep (k : Nat) (hwk : words k = Forms.LogicalShift.Orr.data.encode DecRef.movX1)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  orrKeep I hI inv words Site hCL hS4 hP hClean hDraws k DecRef.movX1 1 rfl
    (by rw [hwk, DecRef.encode_movX1]; decide +kernel) hwk DecRef.movX1_prog hsl s t hR hcyc

theorem movX0Keep (k : Nat) (hwk : words k = Forms.LogicalShift.Orr.data.encode DecRef.movX0)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  orrKeep I hI inv words Site hCL hS4 hP hClean hDraws k DecRef.movX0 0 rfl
    (by rw [hwk, DecRef.encode_movX0]; decide +kernel) hwk DecRef.movX0_prog hsl s t hR hcyc

theorem movzW21Keep (k : Nat) (hwk : words k = Forms.MoveWide.Movz.data.encode DecRef.movzW21)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _ Forms.MoveWide.Movz.data rfl
    (by rw [hwk, DecRef.encode_movzW21]; decide +kernel) _ _ _
    (Forms.MoveWide.writeResult .MoveWideOp_Z DecRef.movzW21)
    (Forms.MoveWide.footprint DecRef.movzW21) DecRef.movzW21 hwk.symm
    (btiCases_shape _ _ _ DecRef.movzW21 _ _ _ DecRef.movzW21_prog real)
    (KitL1.moveWide_hW _ _) 21
    (fun u => KitL1.moveWideG .MoveWideOp_Z DecRef.movzW21 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 21 _ (KitL1.moveWide_hWg .MoveWideOp_Z DecRef.movzW21))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun r => (KitL1.moveWide_kept _ _ r).1))
    (fun r => (KitL1.moveWide_kept _ _ r).2)
    (KitL1.moveWide_hWx _ _) hsl s t hR hcyc

theorem adrpX8Keep (k : Nat) (hwk : words k = Forms.AddressRelative.Adrp.data.encode FreeObj.adrpX8)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _ Forms.AddressRelative.Adrp.data rfl
    (by rw [hwk, FreeObj.encode_adrpX8]; decide +kernel) _ _ _
    (KitL1.addrRelW true FreeObj.adrpX8O)
    (IsaWitness.Forms.Impl.GprResult.footprint FreeObj.adrpX8O.Rd) FreeObj.adrpX8 hwk.symm
    (btiCases_shape _ _ _ FreeObj.adrpX8 _ _ _
      (KitL1.addrRel_prog true Forms.AddressRelative.Adrp.operands FreeObj.adrpX8) real)
    (KitL1.addrRel_hW true FreeObj.adrpX8O) 8 (KitL1.addrRelU true FreeObj.adrpX8O)
    (KitL1.addrRel_hWg true FreeObj.adrpX8O) KitL1.userNZCV
    (KitL1.addrRel_hWf_keep true FreeObj.adrpX8O) (KitL1.addrRel_hK true FreeObj.adrpX8O)
    (KitL1.addrRel_hWx true FreeObj.adrpX8O) hsl s t hR hcyc

theorem lsrW9Keep (k : Nat) (hwk : words k = Forms.Bitfield.Ubfm.data.encode DecRef.lsrW9)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _ Forms.Bitfield.Ubfm.data rfl
    (by rw [hwk, DecRef.encode_lsrW9]; decide +kernel) _ _ _
    (Forms.Bitfield.writeResult false true DecRef.lsrW9 DecRef.lsrW9W DecRef.lsrW9T)
    (Forms.Bitfield.footprint DecRef.lsrW9) DecRef.lsrW9 hwk.symm
    (guardedCases_shape _ _ _ _ DecRef.lsrW9 (by decide +kernel) _ _ _ DecRef.lsrW9_prog real)
    (KitL1.bitfield_hW _ _ _ _ _) 9
    (fun u => KitL1.bitfieldG false true DecRef.lsrW9 DecRef.lsrW9W DecRef.lsrW9T (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 9 _ (KitL1.bitfield_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).1))
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2)
    (KitL1.bitfield_hWx _ _ _ _ _) hsl s t hR hcyc

theorem lsrX8Keep (k : Nat) (hwk : words k = Forms.Bitfield.Ubfm.data.encode DecRef.lsrX8)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _ Forms.Bitfield.Ubfm.data rfl
    (by rw [hwk, DecRef.encode_lsrX8]; decide +kernel) _ _ _
    (Forms.Bitfield.writeResult false true DecRef.lsrX8 DecRef.lsrX8W DecRef.lsrX8T)
    (Forms.Bitfield.footprint DecRef.lsrX8) DecRef.lsrX8 hwk.symm
    (guardedCases_shape _ _ _ _ DecRef.lsrX8 (by decide +kernel) _ _ _ DecRef.lsrX8_prog real)
    (KitL1.bitfield_hW _ _ _ _ _) 8
    (fun u => KitL1.bitfieldG false true DecRef.lsrX8 DecRef.lsrX8W DecRef.lsrX8T (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 8 _ (KitL1.bitfield_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).1))
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2)
    (KitL1.bitfield_hWx _ _ _ _ _) hsl s t hR hcyc

theorem lsrX9Keep (k : Nat) (hwk : words k = Forms.Bitfield.Ubfm.data.encode DecRef.lsrX9)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _ Forms.Bitfield.Ubfm.data rfl
    (by rw [hwk, DecRef.encode_lsrX9]; decide +kernel) _ _ _
    (Forms.Bitfield.writeResult false true DecRef.lsrX9 DecRef.lsrX9W DecRef.lsrX9T)
    (Forms.Bitfield.footprint DecRef.lsrX9) DecRef.lsrX9 hwk.symm
    (guardedCases_shape _ _ _ _ DecRef.lsrX9 (by decide +kernel) _ _ _ DecRef.lsrX9_prog real)
    (KitL1.bitfield_hW _ _ _ _ _) 9
    (fun u => KitL1.bitfieldG false true DecRef.lsrX9 DecRef.lsrX9W DecRef.lsrX9T (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 9 _ (KitL1.bitfield_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).1))
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2)
    (KitL1.bitfield_hWx _ _ _ _ _) hsl s t hR hcyc

theorem ubfxX10Keep (k : Nat) (hwk : words k = Forms.Bitfield.Ubfm.data.encode DecRef.ubfxX10)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _ Forms.Bitfield.Ubfm.data rfl
    (by rw [hwk, DecRef.encode_ubfxX10]; decide +kernel) _ _ _
    (Forms.Bitfield.writeResult false true DecRef.ubfxX10 DecRef.ubfxX10W DecRef.ubfxX10T)
    (Forms.Bitfield.footprint DecRef.ubfxX10) DecRef.ubfxX10 hwk.symm
    (guardedCases_shape _ _ _ _ DecRef.ubfxX10 (by decide +kernel) _ _ _ DecRef.ubfxX10_prog real)
    (KitL1.bitfield_hW _ _ _ _ _) 10
    (fun u => KitL1.bitfieldG false true DecRef.ubfxX10 DecRef.ubfxX10W DecRef.ubfxX10T (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 10 _ (KitL1.bitfield_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).1))
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2)
    (KitL1.bitfield_hWx _ _ _ _ _) hsl s t hR hcyc

theorem andX22Keep (k : Nat) (hwk : words k = Forms.LogicalImm.And.data.encode DecRef.andX22)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _ Forms.LogicalImm.And.data rfl
    (by rw [hwk, DecRef.encode_andX22]; decide +kernel) _ _ _
    (Forms.LogicalImm.resultRegs .LogicalOp_AND false 22#5 8#5 0x7f8#64)
    (Forms.LogicalImm.resultFootprint false 22#5) DecRef.andX22 hwk.symm
    (guardedCases_shape _ _ _ _ DecRef.andX22 (by decide +kernel) _ _ _ DecRef.andX22_prog real)
    (KitL1.logicalImm_hW _ _ _ _ _) 22
    (fun u => Sail.BitVec.zeroExtend
      (KitL1.logicalImmG .LogicalOp_AND 8#5 0x7f8#64 (KitL1.gprVec u)) 64)
    (KitL1.hWg_of_gpr _ 22 (fun g => Sail.BitVec.zeroExtend
      (KitL1.logicalImmG .LogicalOp_AND 8#5 0x7f8#64 g) 64)
      (KitL1.logicalImm_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun _ => rfl))
    (KitL1.logicalImm_kept _ _ _ _ _ (Or.inl (by decide)))
    (KitL1.logicalImm_hWx _ _ _ _ _) hsl s t hR hcyc

theorem andX9Keep (k : Nat) (hwk : words k = Forms.LogicalImm.And.data.encode DecRef.andX9)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) : KeepOut s t :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _ Forms.LogicalImm.And.data rfl
    (by rw [hwk, DecRef.encode_andX9]; decide +kernel) _ _ _
    (Forms.LogicalImm.resultRegs .LogicalOp_AND false 9#5 9#5 0x3ffffffff8#64)
    (Forms.LogicalImm.resultFootprint false 9#5) DecRef.andX9 hwk.symm
    (guardedCases_shape _ _ _ _ DecRef.andX9 (by decide +kernel) _ _ _ DecRef.andX9_prog real)
    (KitL1.logicalImm_hW _ _ _ _ _) 9
    (fun u => Sail.BitVec.zeroExtend
      (KitL1.logicalImmG .LogicalOp_AND 9#5 0x3ffffffff8#64 (KitL1.gprVec u)) 64)
    (KitL1.hWg_of_gpr _ 9 (fun g => Sail.BitVec.zeroExtend
      (KitL1.logicalImmG .LogicalOp_AND 9#5 0x3ffffffff8#64 g) 64)
      (KitL1.logicalImm_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun _ => rfl))
    (KitL1.logicalImm_kept _ _ _ _ _ (Or.inl (by decide)))
    (KitL1.logicalImm_hWx _ _ _ _ _) hsl s t hR hcyc

end Keep
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
