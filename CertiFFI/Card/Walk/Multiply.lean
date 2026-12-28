/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

/-! `MADD`, `MSUB`, `UMULH`, `SMULH`, `UMADDL`, `SMADDL` as walker steps.
Note: `MUL` is the `Ra = 31` alias of `MADD`. -/
open IsaWitness.Release.Export.KitL1 (extraKept_writeX64S flagWrite_hW gprVec hWf_keep hWg_of_gpr rd32G rd64G userNZCV writeX64_gprA writeX64_kept)
open IsaWitness.Release.Export.SvebM1b (btiCases_shape)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
open KitL1
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- Multiply result computed directly from the 31-register GPR file (card-vocabulary pure). -/
def mulVal (op : Forms.Multiply.Operation) (x : Forms.Multiply.Operands)
    (g : Vector (BitVec 64) 31) : BitVec 64 :=
  match op with
  | .uniform true subtract =>
    let acc := if subtract = true then
        ((rd64G x.Ra g).toNat : Int) - ((rd64G x.Rn g).toNat : Int) * ((rd64G x.Rm g).toNat : Int)
      else
        ((rd64G x.Ra g).toNat : Int) + ((rd64G x.Rn g).toNat : Int) * ((rd64G x.Rm g).toNat : Int)
    ArmFull.Functions.integer_subrange acc 63 0
  | .uniform false subtract =>
    let acc := if subtract = true then
        ((rd32G x.Ra g).toNat : Int) - ((rd32G x.Rn g).toNat : Int) * ((rd32G x.Rm g).toNat : Int)
      else
        ((rd32G x.Ra g).toNat : Int) + ((rd32G x.Rn g).toNat : Int) * ((rd32G x.Rm g).toNat : Int)
    Sail.BitVec.zeroExtend (ArmFull.Functions.integer_subrange acc 31 0) 64
  | .widening unsigned =>
    let ra : Int := if unsigned = true then ((rd64G x.Ra g).toNat : Int) else (rd64G x.Ra g).toInt
    let rn : Int := if unsigned = true then ((rd32G x.Rn g).toNat : Int) else (rd32G x.Rn g).toInt
    let rm : Int := if unsigned = true then ((rd32G x.Rm g).toNat : Int) else (rd32G x.Rm g).toInt
    ArmFull.Functions.integer_subrange (ra + rn * rm) 63 0
  | .high unsigned =>
    let rn : Int := if unsigned = true then ((rd64G x.Rn g).toNat : Int) else (rd64G x.Rn g).toInt
    let rm : Int := if unsigned = true then ((rd64G x.Rm g).toNat : Int) else (rd64G x.Rm g).toInt
    ArmFull.Functions.integer_subrange (rn * rm) 127 64

private theorem mulWrite_eq (op : Forms.Multiply.Operation) (x : Forms.Multiply.Operands)
    (r : Regs) :
    Forms.Multiply.writeResult op x r =
      IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd (mulVal op x r.gpr) r := by
  cases op with
  | uniform wide sub => cases wide <;> rfl
  | widening unsigned => rfl
  | high unsigned => rfl

private theorem mulForm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w)
    (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (opFn : D.Fields → Forms.Multiply.Operation)
    (opsFn : D.Fields → Forms.Multiply.Operands)
    (hcases : D.cases = BtiStep.cases (Forms.Multiply.execSpec opFn opsFn) f.seeIndex [])
    (x : D.Fields) (cf : classifyForm w = some f) (enc : D.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (opsFn x).Rd.toNat
        (mulVal (opFn x) (opsFn x) (gprVec (projRegs s)))
        (userNZCV (projRegs s)) := by
  refine regForm r g f D hdata cf f.seeIndex [] (Forms.Multiply.drawSites (opFn x))
    (Forms.Multiply.writeResult (opFn x) (opsFn x))
    (Forms.Multiply.footprint (opsFn x)) x enc ?_
    (fun reg => by rw [mulWrite_eq]; exact flagWrite_hW false _ _ 0#4 reg) (opsFn x).Rd.toNat
    (fun u => mulVal (opFn x) (opsFn x) (gprVec u))
    (hWg_of_gpr _ _ (mulVal (opFn x) (opsFn x))
      (fun reg => by rw [mulWrite_eq, writeX64_gprA]))
    userNZCV
    (hWf_keep _ (fun reg => by rw [mulWrite_eq]; exact (writeX64_kept _ _ reg).1))
    (fun reg => by rw [mulWrite_eq]; exact (writeX64_kept _ _ reg).2)
    (fun reg => by rw [mulWrite_eq]; exact extraKept_writeX64S _ _ reg)
  rw [hcases]
  exact btiCases_shape _ _ _ x _ _ _ rfl Rat

theorem madd {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Multiply.Madd.Fields)
    (cf : classifyForm w = some Forms.Multiply.Madd.form)
    (enc : Forms.Multiply.Madd.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (mulVal (Forms.Multiply.Madd.op x) (Forms.Multiply.Madd.operands x) (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  mulForm r g _ Forms.Multiply.Madd.data rfl
    Forms.Multiply.Madd.op Forms.Multiply.Madd.operands rfl x cf enc

theorem msub {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Multiply.Msub.Fields)
    (cf : classifyForm w = some Forms.Multiply.Msub.form)
    (enc : Forms.Multiply.Msub.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (mulVal (Forms.Multiply.Msub.op x) (Forms.Multiply.Msub.operands x) (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  mulForm r g _ Forms.Multiply.Msub.data rfl
    Forms.Multiply.Msub.op Forms.Multiply.Msub.operands rfl x cf enc

theorem umulh {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Multiply.Umulh.Fields)
    (cf : classifyForm w = some Forms.Multiply.Umulh.form)
    (enc : Forms.Multiply.Umulh.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (mulVal (Forms.Multiply.Umulh.op x) (Forms.Multiply.Umulh.operands x) (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  mulForm r g _ Forms.Multiply.Umulh.data rfl
    Forms.Multiply.Umulh.op Forms.Multiply.Umulh.operands rfl x cf enc

theorem smulh {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Multiply.Smulh.Fields)
    (cf : classifyForm w = some Forms.Multiply.Smulh.form)
    (enc : Forms.Multiply.Smulh.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (mulVal (Forms.Multiply.Smulh.op x) (Forms.Multiply.Smulh.operands x) (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  mulForm r g _ Forms.Multiply.Smulh.data rfl
    Forms.Multiply.Smulh.op Forms.Multiply.Smulh.operands rfl x cf enc

theorem umaddl {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Multiply.Umaddl.Fields)
    (cf : classifyForm w = some Forms.Multiply.Umaddl.form)
    (enc : Forms.Multiply.Umaddl.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (mulVal (Forms.Multiply.Umaddl.op x) (Forms.Multiply.Umaddl.operands x) (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  mulForm r g _ Forms.Multiply.Umaddl.data rfl
    Forms.Multiply.Umaddl.op Forms.Multiply.Umaddl.operands rfl x cf enc

theorem smaddl {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Multiply.Smaddl.Fields)
    (cf : classifyForm w = some Forms.Multiply.Smaddl.form)
    (enc : Forms.Multiply.Smaddl.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (mulVal (Forms.Multiply.Smaddl.op x) (Forms.Multiply.Smaddl.operands x) (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  mulForm r g _ Forms.Multiply.Smaddl.data rfl
    Forms.Multiply.Smaddl.op Forms.Multiply.Smaddl.operands rfl x cf enc

end CertiFFI.Card.Walk
end
