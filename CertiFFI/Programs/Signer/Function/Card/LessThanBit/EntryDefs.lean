/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.CallContract
public import IsaWitness.Release.Export.Assumptions.Routes
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ViewBytes
public import CertiFFI.Card.Bridge.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart

open IsaWitness.Release.Export.SvebAbiView (abiView)
open IsaWitness.Std.UserView.Abi (CodeAt)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.S3RebuildStart (EntryRun)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Std.UserView.Abi IsaWitness.Std.Translate IsaWitness.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.SvebAbiView CertiFFI.Card.Rules.Release.Export.S3Rebuild IsaWitness.Release CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart IsaWitness.Std.Release IsaWitness.Release.Export.Assumptions
set_option autoImplicit false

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
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- **The card's entry facts** at a mid-run state `s` (the state after the caller's `BL`):
ABI facts at `s`, model facts at the cycle start `seeReset s`. `lb` is the ELF load base; the
card's line starts at `img.start lb = base`.

Discharge (reviewer-2): the USER-SIDE fields (`pc`, `x0`, `x1`, `x30`, `retOut`, `code`, `codeIs`,
`start`, `objA`, `objB`) read only what `abiView` reads, so the join's corollary takes them from the
run's user side at the entry index (`(x.states main)[i0]`). The SYSTEM fields (`rdd`, `leafA`,
`leafB`, `walks`, the bounds' page facts, `regime`, `tge`, `irq`, `chip`, `os`, `run`, `cfgScope`,
`emu`, `user`, `ls64`, `cfg0`, `btype`, `btypeNext`) are about the view state's system part and
come from the launch and OS-law invariants (R3/R4, D-VHE), not from a hardware observation;
`canon`/`invAll` are static. -/
structure CardEntry (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base pa pb ret lb : VA) (img : Image)
    (s : State) : Prop where
  /-- Doug (5): the registers at entry. -/
  pc : s.regs._PC = base
  x0 : (track s.regs.gpr).x0 = pa
  x1 : (track s.regs.gpr).x1 = pb
  x30 : (track s.regs.gpr).x30 = ret
  retOut : ret ≠ base
  /-- The code: the image's bytes at the load base, EL0-readable and executable. -/
  code : CodeAt (abiView s) lb img
  codeIs : img.code = codeBytes
  start : img.start lb = base
  /-- The objects' limb fields (`ObjAt`'s `read64` clause). -/
  objA : ∀ i < 4, read64 (abiView s) (addr pa (8 + 8 * i)) = some ([a0, a1, a2, a3].getD i 0)
  objB : ∀ i < 4, read64 (abiView s) (addr pb (8 + 8 * i)) = some ([b0, b1, b2, b3].getD i 0)
  /-- The rest of `XView` at the cycle start (D-READDESCDISJ, D-NORMALLEAF, bounds, walks). -/
  rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  leafA : ∀ i, i < 32 →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pa + 8 + BitVec.ofNat 64 i)
  leafB : ∀ i, i < 32 →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pb + 8 + BitVec.ofNat 64 i)
  boundA : pa.toNat + 40 ≤ 2 ^ 55
  boundB : pb.toNat + 40 ≤ 2 ^ 55
  walks : FetchBacked base (seeReset s)
  boundBase : base.toNat + 140 ≤ 2 ^ 55
  /-- The host configuration (D-VHE: EL2&0 regime, `TGE = 1`; NS IRQs not routed to EL3). -/
  regime : Translate.runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0)
      (seeReset s) = some .Regime_EL20
  tge : ArmFull.Functions._get_HCR_EL2_Type_TGE (ArmFull.Register.HCR_EL2.get (seeReset s).regs)
      = 1#1
  irq : ArmFull.Functions._get_SCR_EL3_Type_IRQ (ArmFull.Register.SCR_EL3.get (seeReset s).regs)
      = 0#1
  /-- The Ready-0 hypotheses of `card_initV`. -/
  chip : ChipPremises (seeReset s)
  os : OsMaintainedPremises (seeReset s)
  run : EntryRun (seeReset s)
  cfgScope : CfgScope (seeReset s)
  emu : ModelEmulatorOff (seeReset s)
  user : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s)
  ls64 : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none
  canon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
    IsaWitness.Release.Export.FormInventory.fullInventory f = some w
  invAll : ∀ f, f ∉ ls64Forms → (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome →
    (inv f).isSome
  cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
    Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56
  align : base.toNat % 4 = 0
  btype : (seeReset s).regs.PSTATE.BTYPE = 0#2
  btypeNext : Register.BTypeNext.get (seeReset s).regs = 0#2

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
