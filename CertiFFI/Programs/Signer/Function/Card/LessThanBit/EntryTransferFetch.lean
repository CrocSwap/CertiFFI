/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferWalk
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformReady
public import CertiFFI.Card.Rules.Release.Export.EntryFetchCfg
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Translate modelFacts_ForArch step_S3ExecChain step_S3MemHelpers)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SveV1Closed
set_option autoImplicit false
attribute [local instance] modelFacts_ForArch arch_ArchFacts_Translate step_S3ExecChain step_S3MemHelpers

/-- The current PC always has a configuration under data backing.
Rebuild B39 at this very endpoint, including after a remap. -/
theorem cfg_of_entry {u : State} (chip : IsaWitness.Release.Export.Assumptions.ChipPremises u)
    (os : IsaWitness.Std.Release.OsMaintainedPremises u) (run : IsaWitness.Release.Export.S3RebuildStart.EntryRun u) :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc u = some acc ∧
      Translate.InScope u u.regs._PC acc c ∧ c.oaBits < 56 := by
  have ready : CycleExecReady u :=
    ⟨⟨os.debugOff, ⟨run.el0, run.aarch64, chip.noAArch32Above,
      chip.securityEncoding, chip.aa64el0, chip.census.pmuCounters⟩,
      os.cycleReady, run.hnoReset⟩, chip.nonSecure⟩
  obtain ⟨c, cfg⟩ := Option.isSome_iff_exists.mp (os.dataBacked.cfg u.regs._PC)
  obtain ⟨acc, fetch, scope⟩ := SvebM1b.fetchScopeAt ready cfg
    (fetch_backed os.dataBacked (fun _ => True) _ trivial c cfg)
  exact ⟨c, acc, fetch, scope, IsaWitness.Release.Export.TwoRunEntryFetch.outputWidth cfg⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
