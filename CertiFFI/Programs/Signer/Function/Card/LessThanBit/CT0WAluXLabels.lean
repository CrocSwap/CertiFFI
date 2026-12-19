/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CardDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun IsaWitness.Forms
set_option autoImplicit false

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)

/-- The two `UserReady` fields `LtbCoreM` lacks, and the cycle's non-secure configuration
(`NonSecureCycle`, which the cycle end label needs: `CT0T6.EndCore.ns`). -/
def ReadyCfg (s : State) : Prop :=
  ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs ∧
    IsaWitness.Std.UserView.NonSecureCycle s.regs

/-- The `I` part of word `k`'s start label. -/
def ltbIX (k : Nat) (s : State) : Prop :=
  (LtbCoreM base pa pb sec r0 s ∧ (k < 33 → s.regs.gpr[0] = pa ∧ s.regs.gpr[1] = pb)) ∧
    ReadyCfg s

/-- Word `k`'s step start label with `ReadyCfg`. -/
noncomputable def ltbSX (k : Nat) : SLab where
  lab := (ltbS base pa pb sec r0 k).lab
  sinv := fun s => ltbIX base pa pb sec r0 k s ∧
    (s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)

/-- The decode end label of word `k`: `ltbES k` with `NonSecureCycle`. -/
noncomputable def ltbESN (k : Nat) : SLab where
  lab := (ltbES base pa pb sec r0 k).lab
  sinv := fun s => (ltbES base pa pb sec r0 k).sinv s ∧
    IsaWitness.Std.UserView.NonSecureCycle s.regs

/-- **O9b, word `k`** at `ltbSX k`. -/
def O9bWordX (real : Type) [SailReal real] (k : Nat) : Prop :=
  SPairM IsaWitness.Std.Leak.eraseValue (ltbSX base pa pb sec r0 k) (ltbSX base pa pb sec r0 k)
    (ltbESN base pa pb sec r0 k) Eq
    (__DecodeExecute (real := real) .__A64 (words k) : SailM Unit)
    (__DecodeExecute (real := real) .__A64 (words k))

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
