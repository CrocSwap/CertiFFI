/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Export.Observed.CycleRows
public import IsaWitness.Release.Export.Observed.Visible
public import IsaWitness.Release.Export.Observed.BankChecks
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.FormInventory
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Execution.Memory.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Release.Export.Retry
open IsaWitness.Release.Instruction.Lanes IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Rules.Release.Observed
open IsaWitness.Release.Observed
set_option autoImplicit false
set_option maxRecDepth 8192
public section
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem structureRole : ∀ op ∈ formsStructureLoads, (op,Kind.structureLoad) ∈ roles := by
  decide +kernel

theorem structureShown {op : Form} (ld : op ∈ formsStructureLoads) {a b : UserRegs}
    (ag : LaneAgree (structureTargets w) a b) : bank op w a b :=
  .inr ⟨.structureLoad,structureRole op ld,vec ag.1 ag.2⟩

theorem shown189 (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (noSvc : Boundary.cycleSvcWord s = none) :
    shownOther real fullInventory s t (projRegs t) := by
  rcases row189Sail start cfg hc nz noSvc with eq|fp|st
  · exact .inl eq
  · exact .inr (.inl fp)
  obtain ⟨_,ec,f,x,dr,w,r,u,d,cs,reach,form,ld,bad,above,finish,eq,lanes⟩ := st
  obtain ⟨ag,_⟩ := weakenFault lanes
  refine .inr (.inr ⟨.inl ec,f,x,dr,w,r,u,d,cs,reach,form,bad,above,finish,?_⟩)
  rw [eq]
  exact structureShown ld ag

omit [SailReal.Laws real] in
theorem options189 (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    {u : State} (bad : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t) (ec : dataClass t)
    {k : Kind} (role : (d.form,k) ∈ roles) (g : Fin 31 → BitVec 64) (v : Fin 32 → BitVec 128) :
    let a := projRegs s
    let m := operands k w (structureTargets w)
    shownOther real inv s t a ∧ shownOther real inv s t (m.assign a g v) :=
  ⟨.inl rfl,.inr (.inr ⟨ec,f,x,dr,w,r,u,d,cs,reach,form,bad,nz,finish,
    .inr ⟨k,role,((operands k w (structureTargets w)).arbitrary _ g v).1⟩⟩)⟩

theorem shown214 (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    {u : State} (bad : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) :
    shownCase d.form w (projRegs r) u (projRegs u) := by
  unfold shownCase
  split
  next ec =>
    have noSvc : ((Boundary.entryEsr u).toNat >>> 26) % 64 ≠ 21 := by omega
    have noFp : ¬ fpTrapExit u := by
      intro fp
      have h := congrArg BitVec.toNat fp
      rw [BitVec.extractLsb'_toNat] at h
      change ((Boundary.entryEsr u).toNat >>> 26) % 64 = 44 at h
      omega
    have original := CertiFFI.Card.Execution.Memory.Lanes.allCase start cfg reach form
    rcases ((weakenCase original u).2 bad nz).2 with direct | svc | fp | ld
    · rcases direct with eq | ⟨_,_,selected⟩
      · exact .inl eq
      exact .inr selected
    · exact (noSvc svc.2.1).elim
    · exact (noFp fp.2.1).elim
    · exact structureShown ld.2.1 ld.2.2.2.1
  next => rfl

theorem options214 {op : Form} {u : State} (ec : dataClass u) (a b : UserRegs) :
    shownCase op w a u b ↔ bank op w a b := by
  unfold shownCase
  split
  · rfl
  next h => exact (h ec).elim

end
end CertiFFI.Card.Rules.Release.Observed
