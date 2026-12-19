/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformHost
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.EntryScope
import IsaWitness.Release.Export.EntryUser
import IsaWitness.Release.Export.TwoRunEntryFetch

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- B38 needs initialized counts. The sentinel permitted by the census
does not suffice. GB10 excludes TME regardless of the transaction depth. -/
theorem userAt {s : State} (m : MatchesChipFull gb10 s.regs)
    (hb : Register.NUM_BREAKPOINTS.get s.regs = (debugResources.breakpoints : Int))
    (hw : Register.NUM_WATCHPOINTS.get s.regs = (debugResources.watchpoints : Int))
    (hc : Register.__num_ctx_breakpoints.get s.regs =
      (debugResources.contextAwareBreakpoints : Int)) :
    CycleKeepsUserOk.userP (seeReset s) :=
  IsaWitness.Release.Export.EntryUser.initialized s debugResources hb hw hc
    (.inl (entryCore s m).intCfg.2.2.1)

/-- B36 and B39 share the endpoint, but the scope of this fetch is
independent of the debug and PMU settings. -/
theorem scopeAt {s : State} (m : MatchesChipFull gb10 s.regs)
    (controls : IsaWitness.Release.EntryScopeFields s)
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (fetch : ifetchAcc s = some acc) (scope : Translate.InScope s s.regs._PC acc c) :
    IsaWitness.Std.Cycle.Proof.CfgScope (seeReset s) ∧
      ∃ (cfg : Translate.Cfg) (access : AccessDescriptor),
        ifetchAcc (seeReset s) = some access ∧
        Translate.InScope (seeReset s) (seeReset s).regs._PC access cfg ∧ cfg.oaBits < 56 :=
  ⟨IsaWitness.Release.entryScope s m controls,
    IsaWitness.Release.Export.TwoRunEntryFetch.atEntry fetch scope⟩

/-- A width of 56 cannot occur at a selected v1 fetch. -/
theorem wrongWidth {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : Translate.InScope s s.regs._PC acc c) : c.oaBits ≠ 56 :=
  Nat.ne_of_lt (IsaWitness.Release.Export.TwoRunEntryFetch.outputWidth h.cfg)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
