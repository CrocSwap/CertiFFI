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

/-- The fields of `CardEntryS` other than `ChipConfAt`: the deployment (a), program (c) and model
fields, and the mixed fields whose (b) part is split out later (module doc). -/
structure CardEntrySRest (base pa pb : BitVec 64) (s : State) : Prop where
  rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  leafA : ∀ i < 32, (Translate.el0ReadByte? (seeReset s) (pa + 8 + BitVec.ofNat 64 i)).isSome →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pa + 8 + BitVec.ofNat 64 i)
  leafB : ∀ i < 32, (Translate.el0ReadByte? (seeReset s) (pb + 8 + BitVec.ofNat 64 i)).isSome →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pb + 8 + BitVec.ofNat 64 i)
  walks : FetchBacked base (seeReset s)
  host : HostCfg (seeReset s)
  os : IsaWitness.Std.Release.OsMaintainedPremises (seeReset s)
  run : CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun (seeReset s)
  cfgScope : IsaWitness.Std.Cycle.Proof.CfgScope (seeReset s)
  emu : ModelEmulatorOff (seeReset s)
  user : CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP (seeReset s)
  cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
    Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56
  btypeNext : Register.BTypeNext.get (seeReset s).regs = 0#2
  /-- Model constant (Doug D2404 (a)). -/
  tlb : Register.__tlb_enabled.get s.regs = false
  /-- A64 at the cycle start (Doug D2404 (a)). -/
  a64 : s.regs.«__ThisInstrEnc» ≠ .__T16

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
