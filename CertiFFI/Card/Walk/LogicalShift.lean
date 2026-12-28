/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

/-! Non-flag-setting shifted-register logical instructions (`AND`, `BIC`, `ORN`, `EOR`) as walker
steps (the twins of `Orr.orr`). -/
open IsaWitness.Release.Export.KitL1 (flagWrite_hW flagWrite_kept gprVec hWg_of_gpr logical_cases logical_hWf logical_hWf_keep logical_hWgA logical_hWx onGpr userNZCV)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open Forms.LogicalShift KitL1

def logicalValue (op : LogicalOp) (inv : Bool) (o : Operands) (s : State) : BitVec 64 :=
  (result op inv o (onGpr (gprVec (projRegs s)))).1

theorem andReg {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : And.Fields)
    (cf : classifyForm w = some And.form) (enc : And.data.encode x = w)
    (good : bad (And.operands x) = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (And.operands x).Rd.toNat
        (logicalValue .LogicalOp_AND false (And.operands x) s) (userNZCV (projRegs s)) :=
  regForm r g _ And.data rfl cf _ _ _
    (writeResult .LogicalOp_AND false false (And.operands x))
    (footprint false (And.operands x)) x enc
    (logical_cases .LogicalOp_AND false false And.operands x _ _ good Rat)
    (fun r => flagWrite_hW _ _ _ _ r) (And.operands x).Rd.toNat
    (fun u => (result .LogicalOp_AND false (And.operands x) (onGpr (gprVec u))).1)
    (hWg_of_gpr _ _ (fun g => (result .LogicalOp_AND false (And.operands x) (onGpr g)).1)
      (logical_hWgA .LogicalOp_AND false false (And.operands x)))
    userNZCV (logical_hWf_keep .LogicalOp_AND false (And.operands x))
    (fun r => flagWrite_kept _ _ _ _ r) (logical_hWx .LogicalOp_AND false false (And.operands x))

theorem bic {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Bic.Fields)
    (cf : classifyForm w = some Bic.form) (enc : Bic.data.encode x = w)
    (good : bad (Bic.operands x) = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (Bic.operands x).Rd.toNat
        (logicalValue .LogicalOp_AND true (Bic.operands x) s) (userNZCV (projRegs s)) :=
  regForm r g _ Bic.data rfl cf _ _ _
    (writeResult .LogicalOp_AND true false (Bic.operands x))
    (footprint false (Bic.operands x)) x enc
    (logical_cases .LogicalOp_AND true false Bic.operands x _ _ good Rat)
    (fun r => flagWrite_hW _ _ _ _ r) (Bic.operands x).Rd.toNat
    (fun u => (result .LogicalOp_AND true (Bic.operands x) (onGpr (gprVec u))).1)
    (hWg_of_gpr _ _ (fun g => (result .LogicalOp_AND true (Bic.operands x) (onGpr g)).1)
      (logical_hWgA .LogicalOp_AND true false (Bic.operands x)))
    userNZCV (logical_hWf_keep .LogicalOp_AND true (Bic.operands x))
    (fun r => flagWrite_kept _ _ _ _ r) (logical_hWx .LogicalOp_AND true false (Bic.operands x))

theorem orn {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Orn.Fields)
    (cf : classifyForm w = some Orn.form) (enc : Orn.data.encode x = w)
    (good : bad (Orn.operands x) = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (Orn.operands x).Rd.toNat
        (logicalValue .LogicalOp_ORR true (Orn.operands x) s) (userNZCV (projRegs s)) :=
  regForm r g _ Orn.data rfl cf _ _ _
    (writeResult .LogicalOp_ORR true false (Orn.operands x))
    (footprint false (Orn.operands x)) x enc
    (logical_cases .LogicalOp_ORR true false Orn.operands x _ _ good Rat)
    (fun r => flagWrite_hW _ _ _ _ r) (Orn.operands x).Rd.toNat
    (fun u => (result .LogicalOp_ORR true (Orn.operands x) (onGpr (gprVec u))).1)
    (hWg_of_gpr _ _ (fun g => (result .LogicalOp_ORR true (Orn.operands x) (onGpr g)).1)
      (logical_hWgA .LogicalOp_ORR true false (Orn.operands x)))
    userNZCV (logical_hWf_keep .LogicalOp_ORR true (Orn.operands x))
    (fun r => flagWrite_kept _ _ _ _ r) (logical_hWx .LogicalOp_ORR true false (Orn.operands x))

theorem eorReg {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Eor.Fields)
    (cf : classifyForm w = some Eor.form) (enc : Eor.data.encode x = w)
    (good : bad (Eor.operands x) = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (Eor.operands x).Rd.toNat
        (logicalValue .LogicalOp_EOR false (Eor.operands x) s) (userNZCV (projRegs s)) :=
  regForm r g _ Eor.data rfl cf _ _ _
    (writeResult .LogicalOp_EOR false false (Eor.operands x))
    (footprint false (Eor.operands x)) x enc
    (logical_cases .LogicalOp_EOR false false Eor.operands x _ _ good Rat)
    (fun r => flagWrite_hW _ _ _ _ r) (Eor.operands x).Rd.toNat
    (fun u => (result .LogicalOp_EOR false (Eor.operands x) (onGpr (gprVec u))).1)
    (hWg_of_gpr _ _ (fun g => (result .LogicalOp_EOR false (Eor.operands x) (onGpr g)).1)
      (logical_hWgA .LogicalOp_EOR false false (Eor.operands x)))
    userNZCV (logical_hWf_keep .LogicalOp_EOR false (Eor.operands x))
    (fun r => flagWrite_kept _ _ _ _ r) (logical_hWx .LogicalOp_EOR false false (Eor.operands x))

theorem andsShift {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Ands.Fields)
    (cf : classifyForm w = some Ands.form) (enc : Ands.data.encode x = w)
    (good : bad (Ands.operands x) = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (Ands.operands x).Rd.toNat
        (logicalValue .LogicalOp_AND false (Ands.operands x) s)
        (result .LogicalOp_AND false (Ands.operands x) (onGpr (gprVec (projRegs s)))).2 :=
  regForm r g _ Ands.data rfl cf _ _ _
    (writeResult .LogicalOp_AND false true (Ands.operands x))
    (footprint true (Ands.operands x)) x enc
    (logical_cases .LogicalOp_AND false true Ands.operands x _ _ good Rat)
    (fun r => flagWrite_hW _ _ _ _ r) (Ands.operands x).Rd.toNat
    (fun u => (result .LogicalOp_AND false (Ands.operands x) (onGpr (gprVec u))).1)
    (hWg_of_gpr _ _ (fun g => (result .LogicalOp_AND false (Ands.operands x) (onGpr g)).1)
      (logical_hWgA .LogicalOp_AND false true (Ands.operands x)))
    (fun u => (result .LogicalOp_AND false (Ands.operands x) (onGpr (gprVec u))).2)
    (logical_hWf .LogicalOp_AND false (Ands.operands x))
    (fun r => flagWrite_kept _ _ _ _ r) (logical_hWx .LogicalOp_AND false true (Ands.operands x))

theorem bicsShift {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Bics.Fields)
    (cf : classifyForm w = some Bics.form) (enc : Bics.data.encode x = w)
    (good : bad (Bics.operands x) = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (Bics.operands x).Rd.toNat
        (logicalValue .LogicalOp_AND true (Bics.operands x) s)
        (result .LogicalOp_AND true (Bics.operands x) (onGpr (gprVec (projRegs s)))).2 :=
  regForm r g _ Bics.data rfl cf _ _ _
    (writeResult .LogicalOp_AND true true (Bics.operands x))
    (footprint true (Bics.operands x)) x enc
    (logical_cases .LogicalOp_AND true true Bics.operands x _ _ good Rat)
    (fun r => flagWrite_hW _ _ _ _ r) (Bics.operands x).Rd.toNat
    (fun u => (result .LogicalOp_AND true (Bics.operands x) (onGpr (gprVec u))).1)
    (hWg_of_gpr _ _ (fun g => (result .LogicalOp_AND true (Bics.operands x) (onGpr g)).1)
      (logical_hWgA .LogicalOp_AND true true (Bics.operands x)))
    (fun u => (result .LogicalOp_AND true (Bics.operands x) (onGpr (gprVec u))).2)
    (logical_hWf .LogicalOp_AND true (Bics.operands x))
    (fun r => flagWrite_kept _ _ _ _ r) (logical_hWx .LogicalOp_AND true true (Bics.operands x))

end CertiFFI.Card.Walk
end
