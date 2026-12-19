/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Release.Export.OtherActual
public import CertiFFI.Card.Execution.Release.Export.ActualHostPC
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

/-! # User Lane L5C (`#190` `EntryCycle357S`): join actual entry regs to exact receipt guard -/

@[expose] public noncomputable section
open IsaWitness.Release
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults CertiFFI.Card.Execution.Release.Export.Host
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.EntryCycleClosed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

/-- **D1210 `EntryCycle357S` (Row 190)**: join non-SVC and SVC entry projected register cases
at 357S + `CfgScope` into `EntryOffset s t`, completely closed down to Sail. -/
theorem entryCycle357S_closed {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S fullInventory inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc) (scope : S3RunScope real @LandScopeQ357S inv s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (other : Boundary.cycleSvcWord s = none → OtherFormRegs real inv s)
    (svc : Boundary.cycleSvcWord s ≠ none → ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
      { projRegs t with pc := (projRegs t).pc - k } = projRegs s ∧
      (k = 4#64 → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21)) :
    EntryOffset s t := by
  by_cases h : Boundary.cycleSvcWord s = none
  · refine ⟨0#64, Or.inl rfl, ?_, fun he => by cases he⟩
    have eq := otherCycle_actual IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr start cfg wr scope hc nz (other h)
    simp [eq]
  · obtain ⟨k, hk, eq, syn⟩ := svc h
    exact ⟨k, hk, eq, fun he => ⟨syn he, h⟩⟩

/-- Converse with host configuration: `k = 4#64 ↔ ESR.EC = 21 ∧ cycleSvcWord s ≠ none`. -/
theorem entryOffset_host_exact {s t : State}
    (off : EntryOffset s t) (pc : EntryHostPC s t) (host : SvcHost s) :
    ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
      { projRegs t with pc := (projRegs t).pc - k } = projRegs s ∧
      (k = 4#64 ↔ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
        Boundary.cycleSvcWord s ≠ none) := by
  obtain ⟨k, hk, eq, syn⟩ := off
  refine ⟨k, hk, eq, syn, ?_⟩
  rintro ⟨ec, word⟩
  have h : (projRegs t).pc - k = (projRegs s).pc := congrArg (fun r => r.pc) eq
  have he := h.trans (pc host ec word).symm
  have ha := congrArg (fun b => (projRegs t).pc - b) he
  simpa [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc, BitVec.add_comm] using ha

/-- Full 357S + `CfgScope` + `SvcHost` exact receipt guard join, completely closed down to Sail. -/
theorem entryCycle357S_host_exact {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S fullInventory inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc) (scope : S3RunScope real @LandScopeQ357S inv s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (host : SvcHost s)
    (other : Boundary.cycleSvcWord s = none → OtherFormRegs real inv s)
    (svc : Boundary.cycleSvcWord s ≠ none → ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
      { projRegs t with pc := (projRegs t).pc - k } = projRegs s ∧
      (k = 4#64 → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21)) :
    ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
      { projRegs t with pc := (projRegs t).pc - k } = projRegs s ∧
      (k = 4#64 ↔ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
        Boundary.cycleSvcWord s ≠ none) :=
  entryOffset_host_exact
    (entryCycle357S_closed start cfg wr scope hc nz other svc)
    (entryHostPC_actual IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr start cfg scope hc)
    host

end CertiFFI.Card.Execution.Release.Export.EntryCycleClosed
end
