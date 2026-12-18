/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.Inventory

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace CertiFFI.Card.Rules.Release.Export.KitLoad
open IsaWitness.Std

open IsaWitness.Forms.Impl
set_option autoImplicit false
variable {F : Type}

/-- The registers after `setX Rt v` and the SPE tail, from the post-read registers `r`. -/
def loadRegs (Rt : BitVec 5) (v : BitVec 64) (r : Regs) : Regs :=
  let r2 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt v r
  if Register.SPESampleInFlight.get r2 then IsaWitness.Forms.Impl.LdstKit.speGPR r2 else r2

/-- The two case programs of `BtiStep.cases E see ks` at `x`. -/
def BtiCaseProg (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat) (x : F)
    (p : Prog) : Prop :=
  p = IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks (E.prog x) ∨
  p = IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks (.test btiFault
    (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => E.prog x) (E.prog x))

end CertiFFI.Card.Rules.Release.Export.KitLoad
end
