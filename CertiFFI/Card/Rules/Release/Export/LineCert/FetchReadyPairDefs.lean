/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3Interrupt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Step.Export.InstructionData.FetchPair
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Export.TwoRunMemPolicy

@[expose] public section

open IsaWitness.Std IsaWitness.Std.UserView

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- What `fetchReady_of_ready` needs at `u` beyond `Ready`: the walk reads and the fetched bytes
public under `pubMem`, and the EL2&0 regime at the PC. -/
abbrev FetchSide (pubMem : Nat → Prop) (u : State) : Prop :=
  IsaWitness.Release.TwoRun.TablesPublic pubMem
      { u with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs u.regs none } ∧
    (∀ (c' : Translate.Cfg) pa upd, Translate.cfgAt u u.regs._PC = some c' →
      Translate.okResult (Translate.translate c' (Translate.memOf u) fetchAccess u.regs._PC) =
        some (pa, upd) → ∀ i < 4, pubMem (pa + i)) ∧
    (∀ c' : Translate.Cfg, Translate.cfgAt u u.regs._PC = some c' → c'.regime = .Regime_EL20)

section FetchPair
end FetchPair
end CertiFFI.Card.Rules.Release.Export.LineCert
