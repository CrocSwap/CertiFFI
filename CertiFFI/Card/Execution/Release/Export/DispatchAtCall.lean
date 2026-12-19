/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.SysErrorCalls
public import CertiFFI.Card.Execution.Release.Export.Retry
public import IsaWitness.Cycle.Export.S3SysRegDispatch
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.Release.Export.SveV1.Step

public section
open IsaWitness.Release
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open CertiFFI.Card.Execution.Proof.Faults IsaWitness.ModelIface.Step.S3SysRegDispatch
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

private theorem facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

/-- Transport the existing chip/OS scope from cycle start to execution. -/
theorem cfgAtReach {inv : InventoryWitnesses} {s f r : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3HypFullG fullInventory inv s c acc) (reach : ReachExec s f r drawn w)
    (cfg : CfgScope s) : CfgScope r := by
  refine facts.cfgScope_sX H.toS3HypG reach ?_ cfg
  intro feature
  unfold featureAt
  rw [(facts.reachExec_execInv H reach).2.2.2]

/-- Derive dispatcher invariants from reachability and chip/OS scope. -/
theorem dispatchAtGap {W : Footprint} {r : State}
    (gap : GapCtx fullInventory W r) (cfg : CfgScope r) : DispatchInvs W r := by
  refine (IsaWitness.Export.S3SysRegDispatch.dispatchAtGap fullInventory
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
    IsaWitness.Export.S4.s4_fetchInstr gap ?_ ?_ cfg.2.2.1 cfg.2.2.2.1 cfg.2.2.2.2).2
  · intro u hu
    change (u.regs.bank_BitVec_64 .MDSCR_EL1).extractLsb' 34 1 = 0#1
    simpa [enSpmAtom, Atom.holds] using (facts.cfgScope_of_gap gap hu cfg).1
  · intro u hu
    change (u.regs.bank_BitVec_64 .PMUSERENR_EL0).extractLsb' 1 1 = 0#1
    simpa [pmuSwAtom, Atom.holds] using (facts.cfgScope_of_gap gap hu cfg).2.1

/-- Specialize the chip/OS scope to the current call and its register-preserving steps. -/
theorem dispatchAtCall {W : Footprint} {r u : State}
    (gap : GapCtx fullInventory W r) (cfg : CfgScope r) (hi : ExecInvP W r u) :
    DispatchInvs [] u := by
  have inv := dispatchAtGap gap cfg
  have same {v : State} (hv : ExecInvW [] u v) : v.regs = u.regs := hv.2
  exact {
    spmOff := fun _ hv => by rw [same hv]; exact inv.spmOff u hi.1
    pmuSwOff := fun _ hv => by rw [same hv]; exact inv.pmuSwOff u hi.1
    pmuUserOff := fun _ hv => by rw [same hv]; exact inv.pmuUserOff u hi.1
    hd := fun _ hv => by rw [same hv]; exact inv.hd u hi.1
    haltedFalse := fun _ hv => by rw [same hv]; exact inv.haltedFalse u hi.1
    hel3 := fun _ hv => by rw [same hv]; exact inv.hel3 u hi.1
    htdcc := fun _ hv => by rw [same hv]; exact inv.htdcc u hi.1
    hcptrEsm := fun _ hv => by rw [same hv]; exact inv.hcptrEsm u hi.1
    hscrPien := fun _ hv => by rw [same hv]; exact inv.hscrPien u hi.1
    hnoPieU := fun _ hv => by rw [same hv]; exact inv.hnoPieU u hi.1
    hnoPoeU := fun _ hv => by rw [same hv]; exact inv.hnoPoeU u hi.1
    noPie := inv.hnoPieU u hi.1
    noPoe := inv.hnoPoeU u hi.1
    tdccSX := inv.htdcc u hi.1
    hpien := inv.hscrPien u hi.1
  }

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
