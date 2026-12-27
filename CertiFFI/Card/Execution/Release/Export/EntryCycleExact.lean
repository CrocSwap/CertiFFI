/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.CensusCycle
public import CertiFFI.Card.Execution.Release.Export.EntryCycleClosed

/-! # User Lane L5C (`#190` `EntryCycle357S`): D1205 class-aware exact receipt guard join -/

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.EntryCycleClosed (entryOffset_host_exact)
open IsaWitness.Release.Export.Faults (knownForms)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open CertiFFI.Card.Execution.Release.Export.EntryCycleClosed IsaWitness.Cycle.Proof.User.Lanes

namespace CertiFFI.Card.Execution.Release.Export.EntryCycleExact
set_option autoImplicit false

/-- **D1210/D1205 `EntryCycle357S` (Row 190)**: join actual entry projected register cases at
357S + `CfgScope` to the exact `SvcHost` receipt guard (`k = 4#64 ↔ ESR.EC = 21 ∧ cycleSvcWord ≠
none`) with class-aware FP-trap and structure-load outcomes, concretely discharged over
`knownForms` (zero undischarged `OtherFormRegs` / `svc` premises, zero `Facts` typeclasses). -/
theorem entryCycle357S_known_exact {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (wr : WitnessedRetry inv s c acc)
    (covered : ∀ f W, inv f = some W → f ∈ knownForms)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (host : SvcHost s) :
    (∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
      { projRegs t with pc := (projRegs t).pc - k } = projRegs s ∧
      (k = 4#64 ↔ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
        Boundary.cycleSvcWord s ≠ none)) ∨
    (Boundary.cycleSvcWord s = none ∧ fpTrapExit t ∧ ProjRegsFP (projRegs s) (projRegs t)) ∨
    StructureEntry real inv s t := by
  obtain ⟨res, pc⟩ := cycleCensus start cfg wr hc nz
  rcases res with (off | struct) | ⟨_, _, _, _, _, d, _, _, _, out, _, _⟩
  · rcases off with exactOff | fp
    · exact .inl (entryOffset_host_exact exactOff pc host)
    · exact .inr (.inl fp)
  · exact .inr (.inr struct)
  · exact absurd (covered d.form d.witness d.inInv) out

end CertiFFI.Card.Execution.Release.Export.EntryCycleExact
end
