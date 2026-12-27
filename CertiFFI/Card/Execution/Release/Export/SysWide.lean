/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.SysErrorCalls
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Step.Export.UserSys
import IsaWitness.ModelIface.Step.Export.S3SysCallsSub
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow

public noncomputable section
open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (TakenRegs)
open IsaWitness.Cycle.Proof.User.Faults
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false
set_option maxHeartbeats 800000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
open IsaWitness.ModelIface.Model
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.Release.Export.Faults

private theorem anyTrap (W : Footprint) (r : State) : Trap024OK W r (fun _ => True) := by
  have preserve : EdscrPreserved12 := fun el rec ret off s t hel ctx quiet brbe take =>
    IsaWitness.ModelIface.Arch.S3El3Traps.Facts.takeException_preserves_edscr el rec ret off s t
      (hel.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) ctx quiet brbe take
  intro v target ec hv he hr
  obtain ⟨t, _, _, run, _⟩ :=
    IsaWitness.ModelIface.Step.Export.S3SysCallsSub.facts.sysTrap024_receipt
      preserve hv target ec he hr
  exact ⟨t, run, trivial⟩

private theorem weakProj {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (v : State) (hv : ExecInvW [] u v) : projRegs v = projRegs r :=
  (projRegs_congr hv.2).trans (projRegs_of_execInvP hi)

theorem read128_errorOK {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (a b c d e t t2 : Int) (hq : ErrorCallQ u (.sys (.read128 a b c d e t t2))) :
    RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.sys (.read128 a b c d e t t2)).run u) := by
  have ho : SysImpOut a c := hq.scope
  have sc := IsaWitness.ModelIface.Step.Export.S3SysCallsSub.facts
  exact projectedSysStep (m := SysOp.run (.read128 a b c d e t t2)) hi
    (sc.read128_step (fun _ _ => trivial) (anyTrap W r) a b c d e t t2 ho u hi.1)
    (fun tr => sc.read128_step (weakProj hi) tr a b c d e t t2 ho)

theorem write128_errorOK {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (a b c d e t t2 : Int) (hq : ErrorCallQ u (.sys (.write128 a b c d e t t2))) :
    RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.sys (.write128 a b c d e t t2)).run u) := by
  have ho : SysImpOut a c := hq.scope
  have sc := IsaWitness.ModelIface.Step.Export.S3SysCallsSub.facts
  exact projectedSysStep (m := SysOp.run (.write128 a b c d e t t2)) hi
    (sc.write128_step (fun _ _ => trivial) (anyTrap W r) a b c d e t t2 ho u hi.1)
    (fun tr => sc.write128_step (weakProj hi) tr a b c d e t t2 ho)

theorem instr128_errorOK {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (a b c d e t t2 : Int) (hq : ErrorCallQ u (.sys (.instr128 a b c d e t t2))) :
    RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.sys (.instr128 a b c d e t t2)).run u) := by
  have ho : SysImpOut a c := hq.scope
  have sc := IsaWitness.ModelIface.Step.Export.S3SysCallsSub.facts
  exact projectedSysStep (m := SysOp.run (.instr128 a b c d e t t2)) hi
    (sc.instr128_step (fun _ _ => trivial) (anyTrap W r) a b c d e t t2 ho u hi.1)
    (fun tr => sc.instr128_step (weakProj hi) tr a b c d e t t2 ho)

theorem instrR_errorOK {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (hg : _get_SCR_EL3_Type_GCSEn (r.regs.bank_BitVec_64 .SCR_EL3) = 0#1)
    (a b c d e t : Int) (hq : ErrorCallQ u (.sys (.instrR a b c d e t))) :
    RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.sys (.instrR a b c d e t)).run u) := by
  have ho : SysScope (.instrR a b c d e t) := hq.scope
  have eq : r.regs.bank_BitVec_64 .SCR_EL3 = u.regs.bank_BitVec_64 .SCR_EL3 := by
    have h := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
      (hi.1.1.2 (.bBitVec_64 .SCR_EL3) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using h
  have sc := IsaWitness.ModelIface.Step.Export.S3SysCallsSub.facts
  exact projectedSysStep (m := SysOp.run (.instrR a b c d e t)) hi
    (sc.instrR_step (fun _ _ => trivial) (anyTrap W r) (fun _ _ => trivial)
      hg a b c d e t ho.2.2 u hi.1)
    (fun tr => sc.instrR_step (weakProj hi) tr
      (fun _ hv ne => absurd hv.1.1.1.1.user.el0 ne) (eq ▸ hg) a b c d e t ho.2.2)

/-- The outer execution supplies the frame and the local execution supplies
the projection, including the system access trap path. -/
theorem sysStepOfRuns {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (m : SailM Unit)
    (outer : Trap024OK W r (fun _ => True) → Ps W r (fun _ => True) (fun _ => True) m)
    (inner : Trap024OK [] u (TakenRegs r) →
      Ps [] u (fun v => projRegs v = projRegs r) (TakenRegs r) m) :
    RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) (m u) :=
  projectedSysStep hi (outer (anyTrap W r) u hi.1) inner

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
