/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Defs.SvcForm
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import OSWitness.Deploy.Execution.PremisesApi

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Proof.Entry (svcForm)
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.Cycle.Proof.User
open OSWitness.Deploy.Execution.Assumptions
open OSWitness.Deploy.Execution.Proof
namespace CertiFFI.Card.Execution.Proof.Entry
set_option autoImplicit false

/-- **M2 `svc_no_retry`**: an SVC instruction word cannot exit via `NoTargetRetryV2` once the
canonical SVC form witness is known never to raise `SEE`. -/
theorem svc_no_retry_of_noSee [IsaWitness.ModelIface.Step.UserSvc.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {canon inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S canon inv s c acc)
    (hw : Boundary.cycleSvcWord s ≠ none)
    (hNoSee : ∀ (W : FormWitness svcForm) (cs : Case W.spec.Fields) (x : W.spec.Fields)
        (sX s1 : State) (e : exception),
      canon svcForm = some W → cs ∈ W.spec.cases → cs.ctx.Holds sX.regs →
      (cs.prog real x).run sX = .error (.User e) s1 → IsSEE e = false) :
    ¬ NoTargetRetryV2 real inv s t := by
  rintro ⟨sF, sX, drawn, w, d, cs, e, s1, _, _, reach, cl, hc, hctx, hrun, see, _⟩
  have svc := svcWord_of_reachExec start.runState.aarch64 start.runState.hnoReset hw reach
  have hf : d.form = svcForm :=
    Option.some.inj ((classify_form cl).symm.trans (classifyForm_svc svc))
  clear cl
  obtain ⟨f, W, hi, x⟩ := d
  dsimp only at hf cs hc hctx hrun
  subst hf
  have hcanon : canon svcForm = some W := start.word.invCanon svcForm W hi
  have hfalse := hNoSee W cs x sX s1 e hcanon hc hctx hrun
  rw [hfalse] at see
  cases see

/-- From a 3-way cycle entry partition (non-SVC ∨ `NoTargetRetryV2` ∨ form entry), an SVC word
whose canonical witness raises no `SEE` must take the form-entry branch. -/
theorem svc_entry_of_partition [IsaWitness.ModelIface.Step.UserSvc.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {canon inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {P : Prop}
    (start : L1CycleStartPremises357S canon inv s c acc)
    (hw : Boundary.cycleSvcWord s ≠ none)
    (hNoSee : ∀ (W : FormWitness svcForm) (cs : Case W.spec.Fields) (x : W.spec.Fields)
        (sX s1 : State) (e : exception),
      canon svcForm = some W → cs ∈ W.spec.cases → cs.ctx.Holds sX.regs →
      (cs.prog real x).run sX = .error (.User e) s1 → IsSEE e = false)
    (hpart : Boundary.cycleSvcWord s = none ∨ NoTargetRetryV2 real inv s t ∨ P) : P := by
  rcases hpart with hNone | hRetry | hForm
  · exact (hw hNone).elim
  · exact (svc_no_retry_of_noSee start hw hNoSee hRetry).elim
  · exact hForm

end CertiFFI.Card.Execution.Proof.Entry
