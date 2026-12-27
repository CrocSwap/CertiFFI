/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.EntryAssembly
public import CertiFFI.Card.Execution.Release.Export.EntryCycleClosed

/-! # User Lane L1 (`#190` `EntryCycle357S`): full-inventory exact receipt guard join -/

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.EntryCycleClosed (entryOffset_host_exact)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open CertiFFI.Card.Execution.Release.Export.EntryCycleClosed IsaWitness.Cycle.Proof.User.Lanes

namespace CertiFFI.Card.Execution.Release.Export.EntryCycleFull
set_option autoImplicit false

/-- **User Lane L1 (`#190` `EntryCycle357S`)**: join actual entry projected register cases at
357S + `CfgScope` to the exact `SvcHost` receipt guard (`k = 4#64 ↔ ESR.EC = 21 ∧ cycleSvcWord ≠
none`) with class-aware FP-trap and structure-load outcomes, concretely discharged over all 785
forms of `fullInventory` (zero `covered`, zero `WitnessedRetry`, zero `Facts` typeclasses). -/
theorem entryCycle357S_full_exact {real : Type} [SailReal real] [SailReal.Laws real]
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (host : SvcHost s) :
    (∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
      { projRegs t with pc := (projRegs t).pc - k } = projRegs s ∧
      (k = 4#64 ↔ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
        Boundary.cycleSvcWord s ≠ none)) ∨
    (Boundary.cycleSvcWord s = none ∧ fpTrapExit t ∧ ProjRegsFP (projRegs s) (projRegs t)) ∨
    StructureEntry real fullInventory s t := by
  obtain ⟨res, pc⟩ := entryAssembly start cfg hc nz
  rcases res with (exactOff | fp) | struct
  · exact .inl (entryOffset_host_exact exactOff pc host)
  · exact .inr (.inl fp)
  · exact .inr (.inr struct)

end CertiFFI.Card.Execution.Release.Export.EntryCycleFull
end
