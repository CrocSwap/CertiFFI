/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView CertiFFI.Card.Execution.Assumptions
set_option autoImplicit false

/-- The system-side entry facts of a view state (ranges from the user side: `base`, `pa`, `pb`). -/
structure CardEntryS (base pa pb : BitVec 64) (s : State) : Prop where
  rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  leafA : ∀ i < 32, (Translate.el0ReadByte? (seeReset s) (pa + 8 + BitVec.ofNat 64 i)).isSome →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pa + 8 + BitVec.ofNat 64 i)
  leafB : ∀ i < 32, (Translate.el0ReadByte? (seeReset s) (pb + 8 + BitVec.ofNat 64 i)).isSome →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pb + 8 + BitVec.ofNat 64 i)
  walks : FetchBacked base (seeReset s)
  host : HostCfg (seeReset s)
  chip : CertiFFI.Card.Execution.Assumptions.ChipPremises (seeReset s)
  os : IsaWitness.Std.Release.OsMaintainedPremises (seeReset s)
  run : CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun (seeReset s)
  cfgScope : IsaWitness.Std.Cycle.Proof.CfgScope (seeReset s)
  emu : ModelEmulatorOff (seeReset s)
  user : CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP (seeReset s)
  cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
    Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56
  btypeNext : Register.BTypeNext.get (seeReset s).regs = 0#2
  /-- Chip configuration (Doug 22:40Z, hardware fact like `chip`): FEAT_DIT and FEAT_SSBS are
  implemented (both gb10 cores, `GB10Data`; decided in `LessThanBitFrame.gb10_dit_ssbs`). Used for
  DIT/SSBS across interrupt + resume (the entry saves them in SPSR only if implemented). -/
  feat : featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true
  /-- Chip configuration (Doug D2404 (a), CT0 condition (A)): FEAT_NV2, FEAT_GCS and
  FEAT_PMUv3_ICNTR are not implemented (both gb10 cores, `GB10Data`; `gb10_feat_off`). -/
  featOff : featureAt s.regs .FEAT_NV2 = false ∧ featureAt s.regs .FEAT_GCS = false ∧
    featureAt s.regs .FEAT_PMUv3_ICNTR = false
  /-- Model constant (Doug D2404 (a)): the model's TLB is disabled (`ModelTlbDisabled`), beside
  `emu` (`IsaWitness.Std.Cycle.ModelTlbDisabled s`, unfolded so the card vocabulary does not grow). -/
  tlb : Register.__tlb_enabled.get s.regs = false
  /-- A64 at the cycle start (Doug D2404 (a)): the last decoded encoding is not T16. On gb10 no core
  implements AArch32 at EL0 (`FEAT_AA32EL0 = false`, `GB10Data`) or above (`ChipPremises`), so no
  T16 encoding is ever decoded. -/
  a64 : s.regs.«__ThisInstrEnc» ≠ .__T16

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
