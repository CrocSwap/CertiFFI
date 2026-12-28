/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

/-! `ADC`, `ADCS`, `SBC`, `SBCS` as walker steps. -/
open IsaWitness.Release.Export.KitL1 (extraKept_ifNZCV extraKept_writeX64S flagWrite_gpr flagWrite_hW flagWrite_kept flagWrite_set gprVec gprVec_projRegs hWf_keep projRegs_nzcv rd32G rd64G userNZCV writeX64_kept)
open IsaWitness.Release.Export.SvebM1b (ExtraKept btiCases_shape extraKept_trans)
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

/-- Carry-arithmetic result computed directly from GPRs and PSTATE.C (card-vocabulary pure). -/
def carryVal (sub : Bool) (x : Forms.AddSubCarry.Operands)
    (g : Vector (BitVec 64) 31) (c : BitVec 1) : BitVec 64 × BitVec 4 :=
  if x.wide then
    ArmFull.Functions.AddWithCarry (rd64G x.Rn g)
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 sub (rd64G x.Rm g)) c
  else
    let rr := ArmFull.Functions.AddWithCarry (rd32G x.Rn g)
      (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 sub (rd32G x.Rm g)) c
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

/-- Carry-arithmetic result computed directly from `UserRegs`. -/
def carryResult (sub : Bool) (x : Forms.AddSubCarry.Operands)
    (u : IsaWitness.Std.UserView.UserRegs) : BitVec 64 × BitVec 4 :=
  carryVal sub x (gprVec u) u.c

private theorem carryWrite_eq (flags sub : Bool) (x : Forms.AddSubCarry.Operands) (r : Regs) :
    Forms.AddSubCarry.writeResult flags sub x r =
      IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd (carryVal sub x r.gpr r.PSTATE.C).1
        (if flags then IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV (carryVal sub x r.gpr r.PSTATE.C).2 r
         else r) := rfl

private theorem carryResult_eq (sub : Bool) (x : Forms.AddSubCarry.Operands)
    (m : IsaWitness.Std.State) (h : m.regs.PSTATE.EL = 0#2) :
    carryResult sub x (projRegs m) = carryVal sub x m.regs.gpr m.regs.PSTATE.C := by
  have hc : (projRegs m).c = m.regs.PSTATE.C := (projRegs_nzcv m h).2.2.1
  unfold carryResult
  rw [hc, gprVec_projRegs]

private theorem carryWrite_hW (flags sub : Bool) (x : Forms.AddSubCarry.Operands) (r : Regs) :
    (Forms.AddSubCarry.writeResult flags sub x r)._PC = r._PC ∧
    Register.__BranchTaken.get (Forms.AddSubCarry.writeResult flags sub x r) =
      Register.__BranchTaken.get r ∧
    (Forms.AddSubCarry.writeResult flags sub x r).PSTATE.EL = r.PSTATE.EL := by
  rw [carryWrite_eq]
  exact flagWrite_hW flags x.Rd (carryVal sub x r.gpr r.PSTATE.C).1 (carryVal sub x r.gpr r.PSTATE.C).2 r

private theorem carryWrite_kept (flags sub : Bool) (x : Forms.AddSubCarry.Operands) (r : Regs) :
    (Forms.AddSubCarry.writeResult flags sub x r).SP_EL0 = r.SP_EL0 ∧
    (Forms.AddSubCarry.writeResult flags sub x r)._Z = r._Z ∧
    (Forms.AddSubCarry.writeResult flags sub x r).FPCR = r.FPCR ∧
    (Forms.AddSubCarry.writeResult flags sub x r).FPSR = r.FPSR ∧
    (Forms.AddSubCarry.writeResult flags sub x r).bank_BitVec_64 .TPIDR_EL0 =
      r.bank_BitVec_64 .TPIDR_EL0 ∧
    (Forms.AddSubCarry.writeResult flags sub x r).bank_BitVec_64 .TPIDRRO_EL0 =
      r.bank_BitVec_64 .TPIDRRO_EL0 := by
  rw [carryWrite_eq]
  exact flagWrite_kept flags x.Rd (carryVal sub x r.gpr r.PSTATE.C).1 (carryVal sub x r.gpr r.PSTATE.C).2 r

private theorem carryWrite_extra (flags sub : Bool) (x : Forms.AddSubCarry.Operands) (r : Regs) :
    ExtraKept r (Forms.AddSubCarry.writeResult flags sub x r) := by
  rw [carryWrite_eq]
  exact extraKept_trans (extraKept_ifNZCV flags (carryVal sub x r.gpr r.PSTATE.C).2 r)
    (extraKept_writeX64S x.Rd (carryVal sub x r.gpr r.PSTATE.C).1 _)

private theorem carryWrite_gpr (flags sub : Bool) (x : Forms.AddSubCarry.Operands)
    (m : IsaWitness.Std.State) (hm : m.regs.PSTATE.EL = 0#2) :
    (Forms.AddSubCarry.writeResult flags sub x m.regs).gpr =
      m.regs.gpr.setIfInBounds x.Rd.toNat (carryResult sub x (projRegs m)).1 := by
  rw [carryWrite_eq, carryResult_eq sub x m hm]
  exact flagWrite_gpr flags x.Rd (carryVal sub x m.regs.gpr m.regs.PSTATE.C).1
    (carryVal sub x m.regs.gpr m.regs.PSTATE.C).2 m.regs

private theorem carryWrite_nzcv (flags sub : Bool) (x : Forms.AddSubCarry.Operands)
    (m : IsaWitness.Std.State) (hm : m.regs.PSTATE.EL = 0#2) :
    (Forms.AddSubCarry.writeResult flags sub x m.regs).PSTATE.N =
      Sail.BitVec.extractLsb (if flags then (carryResult sub x (projRegs m)).2 else userNZCV (projRegs m)) 3 3 ∧
    (Forms.AddSubCarry.writeResult flags sub x m.regs).PSTATE.Z =
      Sail.BitVec.extractLsb (if flags then (carryResult sub x (projRegs m)).2 else userNZCV (projRegs m)) 2 2 ∧
    (Forms.AddSubCarry.writeResult flags sub x m.regs).PSTATE.C =
      Sail.BitVec.extractLsb (if flags then (carryResult sub x (projRegs m)).2 else userNZCV (projRegs m)) 1 1 ∧
    (Forms.AddSubCarry.writeResult flags sub x m.regs).PSTATE.V =
      Sail.BitVec.extractLsb (if flags then (carryResult sub x (projRegs m)).2 else userNZCV (projRegs m)) 0 0 := by
  cases flags
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hWf_keep (Forms.AddSubCarry.writeResult false sub x)
      (fun reg => by rw [carryWrite_eq]; exact (writeX64_kept x.Rd (carryVal sub x reg.gpr reg.PSTATE.C).1 reg).1) m hm
  · simp only [↓reduceIte]
    rw [carryWrite_eq, carryResult_eq sub x m hm]
    exact flagWrite_set x.Rd (carryVal sub x m.regs.gpr m.regs.PSTATE.C).1
      (carryVal sub x m.regs.gpr m.regs.PSTATE.C).2 m.regs

private theorem carryForm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w)
    (flags sub : Bool) (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (opsFn : D.Fields → Forms.AddSubCarry.Operands)
    (hcases : D.cases = BtiStep.cases (Forms.AddSubCarry.execSpec flags sub opsFn) f.seeIndex [])
    (x : D.Fields) (cf : classifyForm w = some f) (enc : D.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (opsFn x).Rd.toNat
        (carryResult sub (opsFn x) (projRegs s)).1
        (if flags then (carryResult sub (opsFn x) (projRegs s)).2 else userNZCV (projRegs s)) := by
  refine regForm r g f D hdata cf f.seeIndex [] Forms.AddSubCarry.drawSites
    (Forms.AddSubCarry.writeResult flags sub (opsFn x))
    (Forms.AddSubCarry.footprint flags (opsFn x)) x enc ?_
    (carryWrite_hW flags sub (opsFn x)) (opsFn x).Rd.toNat
    (fun u => (carryResult sub (opsFn x) u).1)
    (carryWrite_gpr flags sub (opsFn x))
    (fun u => if flags then (carryResult sub (opsFn x) u).2 else userNZCV u)
    (carryWrite_nzcv flags sub (opsFn x))
    (carryWrite_kept flags sub (opsFn x))
    (carryWrite_extra flags sub (opsFn x))
  rw [hcases]
  exact btiCases_shape _ _ _ x _ _ _ rfl Rat

theorem adc {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.AddSubCarry.Adc.Fields)
    (cf : classifyForm w = some Forms.AddSubCarry.Adc.form)
    (enc : Forms.AddSubCarry.Adc.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (carryResult false (Forms.AddSubCarry.Adc.operands x) (projRegs s)).1
        (userNZCV (projRegs s)) :=
  carryForm r g false false _ Forms.AddSubCarry.Adc.data rfl
    Forms.AddSubCarry.Adc.operands rfl x cf enc

theorem adcs {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.AddSubCarry.Adcs.Fields)
    (cf : classifyForm w = some Forms.AddSubCarry.Adcs.form)
    (enc : Forms.AddSubCarry.Adcs.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (carryResult false (Forms.AddSubCarry.Adcs.operands x) (projRegs s)).1
        (carryResult false (Forms.AddSubCarry.Adcs.operands x) (projRegs s)).2 :=
  carryForm r g true false _ Forms.AddSubCarry.Adcs.data rfl
    Forms.AddSubCarry.Adcs.operands rfl x cf enc

theorem sbc {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.AddSubCarry.Sbc.Fields)
    (cf : classifyForm w = some Forms.AddSubCarry.Sbc.form)
    (enc : Forms.AddSubCarry.Sbc.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (carryResult true (Forms.AddSubCarry.Sbc.operands x) (projRegs s)).1
        (userNZCV (projRegs s)) :=
  carryForm r g false true _ Forms.AddSubCarry.Sbc.data rfl
    Forms.AddSubCarry.Sbc.operands rfl x cf enc

theorem sbcs {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.AddSubCarry.Sbcs.Fields)
    (cf : classifyForm w = some Forms.AddSubCarry.Sbcs.form)
    (enc : Forms.AddSubCarry.Sbcs.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (carryResult true (Forms.AddSubCarry.Sbcs.operands x) (projRegs s)).1
        (carryResult true (Forms.AddSubCarry.Sbcs.operands x) (projRegs s)).2 :=
  carryForm r g true true _ Forms.AddSubCarry.Sbcs.data rfl
    Forms.AddSubCarry.Sbcs.operands rfl x cf enc

end CertiFFI.Card.Walk
end
