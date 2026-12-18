/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Export.ProgramRunUser
/-!
# IsaWitness.Release.Export.CardCycle

D2c/D2e: a cycle outcome is a user cycle exactly when it ends at EL0. Every exception outcome
(`CycleExc`: an interrupt entry, or a fetch, taken or undefined synchronous entry) ends above EL0,
because the entry sets EL ∈ {1, 2, 3} and the cycle end (`EndOfInstructionPost`) keeps EL. So
from S3's run and outcome at `seeReset s`, EL0 at the end state alone gives `UserCycle`.
-/

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.CardCycle
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model

private theorem el_ne0 {el : BitVec 2} (h : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) : el ≠ 0#2 := by
  rcases h with rfl | rfl | rfl <;> decide

/-- Every exception outcome of a cycle ends above EL0. -/
theorem cycleExc_el_ne0 {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} {cls : ExceptionClass} (h : CycleExc real inv s t cls) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  rcases h with ⟨_, el, _, _, _, hel, _, htel, _⟩ | hs
  · rw [htel]; exact el_ne0 hel
  · cases hs with
    | fetch _ _ tE _ _ _ hout hend =>
      obtain ⟨el, _, _, _, hel, _, htel, _⟩ := hout
      rw [hend.2.1.elPreserved, htel]; exact el_ne0 hel
    | taken _ _ _ _ tE _ _ _ _ _ _ _ hout hend =>
      obtain ⟨el, _, _, _, hel, _, htel, _⟩ := hout
      rw [hend.2.1.elPreserved, htel]; exact el_ne0 hel
    | undefined _ _ _ _ _ _ _ _ _ _ _ _ _ _ hout =>
      obtain ⟨el, _, _, _, hel, _, htel, _⟩ := hout
      rw [htel]; exact el_ne0 hel

/-- A cycle that ends at EL0 takes no exception. -/
theorem noExc_of_el0 {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} (h0 : t.regs.PSTATE.EL = 0#2) : ∀ cls, ¬ CycleExc real inv s t cls :=
  fun _ h => cycleExc_el_ne0 h h0

/-- **D2c/D2e.** S3's run and outcome at `seeReset s`, ending at EL0, are a user cycle. -/
theorem userCycle_of_el0 {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State}
    (hrun : (__TopLevel (real := real) () : SailM Unit) (seeReset s) = .ok () t)
    (hout : CycleOutcome real inv (seeReset s) t) (h0 : t.regs.PSTATE.EL = 0#2) :
    UserCycle real inv s t :=
  ⟨hrun, hout, noExc_of_el0 h0, h0⟩

/-- A user cycle's outcome is the `.instr` arm: an exception arm would end above EL0. -/
theorem el0_iff_userCycle {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State}
    (hrun : (__TopLevel (real := real) () : SailM Unit) (seeReset s) = .ok () t)
    (hout : CycleOutcome real inv (seeReset s) t) :
    UserCycle real inv s t ↔ t.regs.PSTATE.EL = 0#2 :=
  ⟨fun h => h.2.2.2, userCycle_of_el0 hrun hout⟩

/-- **D2 per-form arm (the interface the card's form arms meet).** At the cycle start `u` (the
card's `seeReset s`) with fetched word `w`: every executing form and case that the cycle reaches
for `w` runs normally and stays at EL0. The register-form arm (surge) and the LDP and RET arms
(sve-byte) discharge it from the card's Site premises. -/
def FormRunOkAt (real : Type) [SailReal real] (inv : InventoryWitnesses) (u : State)
    (w : BitVec 32) : Prop :=
  ∀ sF sX sExec (drawn : __InstrEnc × BitVec 32) (d : DecodedForm inv)
    (cs : Case d.witness.spec.Fields),
    ReachExec u sF sX drawn w → ExecForm real inv w sX sExec d cs →
    ∃ sMid, (cs.prog real d.fields).run sExec = .ok () sMid ∧ sMid.regs.PSTATE.EL = 0#2

end CertiFFI.Card.Rules.Release.Export.CardCycle
end
