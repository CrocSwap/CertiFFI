/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

/-! `EXTR`, `RBIT`, and `REV` (byte reversal) as walker steps. -/
open IsaWitness.Release.Export.KitL1 (extraKept_writeX64S flagWrite_hW gprVec gprVec_projRegs hWf_keep hWg_of_gpr onGpr rd32G rd64G userNZCV writeX64_gprA writeX64_kept)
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

/-- Extract result computed directly from the GPR file (card-vocabulary pure). -/
def extrVal (x : Forms.Extract.Operands) (g : Vector (BitVec 64) 31) : BitVec 64 :=
  if (x.sf == 1#1) = true then
    BitVec.extractLsb' x.lsb.toNat 64 (rd64G x.Rn g +++ rd64G x.Rm g)
  else
    BitVec.setWidth 64 (BitVec.extractLsb' x.lsb.toNat 32 (rd32G x.Rn g +++ rd32G x.Rm g))

private theorem extr_eq (x : Forms.Extract.Operands) (r : Regs) :
    Forms.Extract.result x r = extrVal x r.gpr := rfl

theorem extr {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Extract.Extr.Fields)
    (cf : classifyForm w = some Forms.Extract.Extr.form)
    (enc : Forms.Extract.Extr.data.encode x = w)
    (good : Forms.Extract.bad (Forms.Extract.Extr.operands x) = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (extrVal (Forms.Extract.Extr.operands x) (gprVec (projRegs s)))
        (userNZCV (projRegs s)) := by
  refine regForm r g _ Forms.Extract.Extr.data rfl cf
    Forms.Extract.Extr.form.seeIndex [] []
    (fun reg => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd
      (Forms.Extract.result (Forms.Extract.Extr.operands x) reg) reg)
    (IsaWitness.Forms.Impl.GprResult.footprint x.Rd) x enc ?_
    (fun reg => flagWrite_hW false _ _ 0#4 reg) x.Rd.toNat
    (fun u => extrVal (Forms.Extract.Extr.operands x) (gprVec u))
    (fun m _ => by
      change (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd
        (Forms.Extract.result (Forms.Extract.Extr.operands x) m.regs) m.regs).gpr = _
      rw [extr_eq, gprVec_projRegs, writeX64_gprA])
    userNZCV
    (hWf_keep _ (fun reg => (writeX64_kept _ _ reg).1))
    (fun reg => (writeX64_kept _ _ reg).2)
    (fun reg => extraKept_writeX64S _ _ reg)
  exact btiCases_shape _ _ _ x _ _ _ (by
    simp only [Forms.Extract.execSpec, Forms.Extract.execProg, good, Bool.false_eq_true, ↓reduceIte]
    rfl) Rat

private theorem rbit_onGpr (x : Forms.Reversal.Bit.Operands) (r : Regs) :
    Forms.Reversal.Bit.result x r = Forms.Reversal.Bit.result x (onGpr r.gpr) := by
  unfold Forms.Reversal.Bit.result
  split <;> rfl

theorem rbit {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Reversal.Rbit.Fields)
    (cf : classifyForm w = some Forms.Reversal.Rbit.form)
    (enc : Forms.Reversal.Rbit.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (Forms.Reversal.Bit.result (Forms.Reversal.Rbit.operands x) (onGpr (gprVec (projRegs s))))
        (userNZCV (projRegs s)) := by
  refine regForm r g _ Forms.Reversal.Rbit.data rfl cf
    Forms.Reversal.Rbit.form.seeIndex [] Forms.Reversal.Bit.sites
    (fun reg => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd
      (Forms.Reversal.Bit.result (Forms.Reversal.Rbit.operands x) reg) reg)
    (IsaWitness.Forms.Impl.GprResult.footprint x.Rd) x enc ?_
    (fun reg => flagWrite_hW false _ _ 0#4 reg) x.Rd.toNat
    (fun u => Forms.Reversal.Bit.result (Forms.Reversal.Rbit.operands x) (onGpr (gprVec u)))
    (hWg_of_gpr _ _ (fun g => Forms.Reversal.Bit.result (Forms.Reversal.Rbit.operands x) (onGpr g))
      (fun reg => by rw [rbit_onGpr, writeX64_gprA]))
    userNZCV
    (hWf_keep _ (fun reg => (writeX64_kept _ _ reg).1))
    (fun reg => (writeX64_kept _ _ reg).2)
    (fun reg => extraKept_writeX64S _ _ reg)
  exact btiCases_shape _ _ _ x _ _ _ rfl Rat

private theorem rev_onGpr (shape : Forms.Reversal.Byte.Shape) (rn : BitVec 5) (r : Regs) :
    Forms.Reversal.Byte.value shape rn r = Forms.Reversal.Byte.value shape rn (onGpr r.gpr) := by
  cases shape <;> rfl

theorem rev {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Reversal.Rev.Fields)
    (cf : classifyForm w = some Forms.Reversal.Rev.form)
    (enc : Forms.Reversal.Rev.data.encode x = w)
    (shape : Forms.Reversal.Byte.Shape)
    (hshape : (Forms.Reversal.Rev.operands x).shape = some shape) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (Forms.Reversal.Byte.value shape x.Rn (onGpr (gprVec (projRegs s))))
        (userNZCV (projRegs s)) := by
  refine regForm r g _ Forms.Reversal.Rev.data rfl cf
    Forms.Reversal.Rev.form.seeIndex [] Forms.Reversal.Byte.sites
    (fun reg => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd
      (Forms.Reversal.Byte.value shape x.Rn reg) reg)
    (IsaWitness.Forms.Impl.GprResult.footprint x.Rd) x enc ?_
    (fun reg => flagWrite_hW false _ _ 0#4 reg) x.Rd.toNat
    (fun u => Forms.Reversal.Byte.value shape x.Rn (onGpr (gprVec u)))
    (hWg_of_gpr _ _ (fun g => Forms.Reversal.Byte.value shape x.Rn (onGpr g))
      (fun reg => by rw [rev_onGpr, writeX64_gprA]))
    userNZCV
    (hWf_keep _ (fun reg => (writeX64_kept _ _ reg).1))
    (fun reg => (writeX64_kept _ _ reg).2)
    (fun reg => extraKept_writeX64S _ _ reg)
  exact btiCases_shape _ _ _ x _ _ _ (by
    simp only [Forms.Reversal.Byte.execSpec, Forms.Reversal.Byte.execProg, hshape]
    rfl) Rat

private theorem lsrv_onGpr (x : Forms.VariableShift.Operands) (r : Regs) :
    Forms.VariableShift.result .ShiftType_LSR x r =
      Forms.VariableShift.result .ShiftType_LSR x (onGpr r.gpr) := by
  simp only [Forms.VariableShift.result]
  rfl

theorem lsrv {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.VariableShift.Lsrv.Fields)
    (cf : classifyForm w = some Forms.VariableShift.Lsrv.form)
    (enc : Forms.VariableShift.Lsrv.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (Forms.VariableShift.result .ShiftType_LSR (Forms.VariableShift.Lsrv.operands x)
          (onGpr (gprVec (projRegs s))))
        (userNZCV (projRegs s)) := by
  refine regForm r g _ Forms.VariableShift.Lsrv.data rfl cf
    Forms.VariableShift.Lsrv.form.seeIndex [] []
    (fun reg => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd
      (Forms.VariableShift.result .ShiftType_LSR (Forms.VariableShift.Lsrv.operands x) reg) reg)
    (IsaWitness.Forms.Impl.GprResult.footprint x.Rd) x enc ?_
    (fun reg => flagWrite_hW false _ _ 0#4 reg) x.Rd.toNat
    (fun u => Forms.VariableShift.result .ShiftType_LSR (Forms.VariableShift.Lsrv.operands x)
      (onGpr (gprVec u)))
    (hWg_of_gpr _ _ (fun g => Forms.VariableShift.result .ShiftType_LSR
      (Forms.VariableShift.Lsrv.operands x) (onGpr g))
      (fun reg => by rw [lsrv_onGpr, writeX64_gprA]))
    userNZCV
    (hWf_keep _ (fun reg => (writeX64_kept _ _ reg).1))
    (fun reg => (writeX64_kept _ _ reg).2)
    (fun reg => extraKept_writeX64S _ _ reg)
  exact btiCases_shape _ _ _ x _ _ _ rfl Rat

end CertiFFI.Card.Walk
end
