/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluXLabels

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WRet
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
set_option autoImplicit false

variable {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs}

/-- Word 34's start-label `I` part: `ltbIX 34` and BRBE absent (`FEAT_BRBE = false`, the chip
premise `CycleInterruptEntryConfig`; D2049 (2) option (b): no `MDCR_EL3.SBRBE` fact). -/
def ltbIR (s : State) : Prop :=
  ltbIX base pa pb sec r0 34 s ∧ featureAt s.regs .FEAT_BRBE = false

/-- Word 34's step start label: `ltbSX 34` with BRBE absent. -/
noncomputable def ltbSR : SLab where
  lab := (ltbS base pa pb sec r0 34).lab
  sinv := fun s => ltbIR (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0) s ∧
    (s.regs._PC = base + BitVec.ofNat 64 (4 * 34) ∧ Register.SEE.get s.regs = -1)

/-- **O9b, word 34** at `ltbSR`. -/
def O9bWordR (real : Type) [SailReal real] : Prop :=
  SPairM IsaWitness.Std.Leak.eraseValue (ltbSR (base := base) (pa := pa) (pb := pb) (sec := sec)
    (r0 := r0)) (ltbSR (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0))
    (ltbESN base pa pb sec r0 34) Eq
    (__DecodeExecute (real := real) .__A64 (words 34) : SailM Unit)
    (__DecodeExecute (real := real) .__A64 (words 34))

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WRet
