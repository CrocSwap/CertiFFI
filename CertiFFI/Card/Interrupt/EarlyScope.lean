/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.EarlyControls
import IsaWitness.Release.Export.EntryFetchCfg
import IsaWitness.Release.Export.TwoRunEntryFetch
import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.WalkDisjoint
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
namespace CertiFFI.Card.Interrupt.EarlyControls
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
  IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
set_option autoImplicit false

/-- Rebuild the descriptor at the actual PC, including after a remap.
The data walk covers all descriptor reads of the instruction walk. -/
theorem scope {s : State} (h : EarlyControls s) (backed : DataMemoryBacked s) :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc s = some acc ∧
      Translate.InScope s s.regs._PC acc c ∧ c.oaBits < 56 := by
  have ready : CycleExecReady s :=
    ⟨⟨h.ready.cfg.debugOff,⟨h.ready.el0,h.ready.aarch64,h.ready.noAArch32Above,
      h.ready.securityEncoding,h.ready.aa64el0,h.ready.census.pmuCounters⟩,
      h.ready.cfg.cycleReady,h.noReset⟩,h.ns⟩
  obtain ⟨c,cfg⟩ := Option.isSome_iff_exists.mp (backed.cfg s.regs._PC)
  obtain ⟨acc,got,sc⟩ := IsaWitness.Release.Export.SvebM1b.fetchScopeAt ready cfg (by
    intro a rd
    have data := IsaWitness.Cycle.Proof.User.Translation.reads_subset_data _ _ _ _ rd
    exact backed.walkBacked _ _ cfg _ rfl a data)
  exact ⟨c,acc,got,sc,IsaWitness.Release.Export.TwoRunEntryFetch.outputWidth cfg⟩

end CertiFFI.Card.Interrupt.EarlyControls
end
