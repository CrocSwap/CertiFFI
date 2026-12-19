/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false
variable {F : Type}

/-- The offset of a register-offset load: `X[Rm]` extended and shifted. -/
def regOff (Rm : BitVec 5) (ext : ExtendType) (sh : Nat) (r : Regs) : BitVec 64 :=
  IsaWitness.Std.Forms.AddSubExtend.regValue ext sh
    (IsaWitness.Std.Forms.AddSubShift.rd64 Rm r)

/-- The case programs of `EodCases.cases Dp see ks` at `x`: the decode prefix, then `Dp b x`. -/
def RegCaseProg (Dp : Bool → F → Prog) (see : Int) (ks : List Nat) (x : F) (p : Prog) : Prop :=
  ∃ b, p = IsaWitness.Std.BtiStep.decodePrefix see ks (Dp b x)

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
