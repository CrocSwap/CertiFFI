/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOff
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
import CertiFFI.Card.Bridge.ModelIface.Core.Export.TwoRunFacts

/-! Readiness, SEE and profiling facts at the CT0 entry states. -/

public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
open IsaWitness.Release.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Forms IsaWitness.Forms.Impl
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
set_option autoImplicit false

/-- The CT0 witness entry states are RET-ready, with SEE clean and profiling off. -/
theorem retR_nonvacuous (k : Bool) :
    UserReady Impl.Forms.Branch.RET.form (stK k) ∧ Register.SEE.get (stK k).regs = -1 ∧
      ProfOffInv (stK k).regs := by
  have hsee : Register.SEE.get regsK = -1 := by decide +kernel
  have hb : IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR (stK k).regs := by
    rw [regs_stK]; unfold IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR; decide +kernel
  have hp : IsaWitness.Forms.TwoRun.ProfInv (stK k).regs := by
    rw [regs_stK]; unfold IsaWitness.Forms.TwoRun.ProfInv; decide +kernel
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hpo : ProfOffInv (stK k).regs := profOffInv_of_off (off k) hb hp
  refine ⟨⟨el, nRW, (chip k).aa64el0, ?_, ?_, (chip k).noAArch32Above,
    (chip k).implementationParameters, (chip k).securityEncoding, census⟩, hsee, hpo⟩
  · show Register.SEE.get regsK < _
    rw [hsee]; decide
  · intro fl h; cases h

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
