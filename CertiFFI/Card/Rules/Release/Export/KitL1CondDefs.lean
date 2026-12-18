/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import CertiFFI.Card.Rules.Release.Export.KitL1ValDefs
public import IsaWitness.Forms.Export.Inventory

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.Std IsaWitness.Std.UserView

open IsaWitness.Std.BtiStep
set_option autoImplicit false

/-- `holds cond` on the user view's flags. -/
def holdsU (cond : BitVec 4) (u : UserRegs) : Bool :=
  IsaWitness.Forms.Impl.Forms.Conditional.holds cond
    { (default : ProcState) with N := u.n, Z := u.z, C := u.c, V := u.v }

/-- The selected value over the user view: `Xn` if the condition holds, else `Xm` altered
(`CSEL`: `Xm`; `CSINC`: `Xm + 1`; `CSINV`: `~Xm`; `CSNEG`: `~Xm + 1 = -Xm`); 32-bit forms
zero-extend. -/
def selectU (inc inv : Bool) (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands)
    (u : UserRegs) : BitVec 64 :=
  IsaWitness.Forms.Impl.Forms.Conditional.selectValue inc inv (holdsU o.condition u) o
    (onGpr (gprVec u))

/-- The case-program shape of a conditional select at operands `o`. -/
def SelShape (see : Int) (ks : List Nat) (inc inv : Bool)
    (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands) (p : Prog) : Prop :=
  ∃ bti : Bool, p = decodePrefix see ks (if bti then .test btiFault
    (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ =>
      IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select inc inv) o)
    (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select inc inv) o)
    else IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select inc inv) o)

/-- The user-visible effect of a conditional select's run from registers `a` (the arm decided by
the condition on `a`'s flags), as a relation to the end registers `b`. -/
def SelPost (incr invt : Bool) (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands)
    (a b : Regs) : Prop :=
  b.gpr = a.gpr.setIfInBounds o.Rd.toNat (IsaWitness.Forms.Impl.Forms.Conditional.selectValue incr
    invt (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition a.PSTATE) o a) ∧
  b._PC = a._PC ∧ Register.__BranchTaken.get b = Register.__BranchTaken.get a ∧
  b.PSTATE = a.PSTATE ∧ b.SP_EL0 = a.SP_EL0 ∧ b._Z = a._Z ∧ b.FPCR = a.FPCR ∧ b.FPSR = a.FPSR ∧
  b.bank_BitVec_64 .TPIDR_EL0 = a.bank_BitVec_64 .TPIDR_EL0 ∧
  b.bank_BitVec_64 .TPIDRRO_EL0 = a.bank_BitVec_64 .TPIDRRO_EL0

end CertiFFI.Card.Rules.Release.Export.KitL1
