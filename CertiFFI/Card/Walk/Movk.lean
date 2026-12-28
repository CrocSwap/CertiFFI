/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

/-! `MOVK` as a walker step (the twin of `Immediate.movz` and `MovnAdr.movn`). -/
open IsaWitness.Release.Export.KitL1 (gprVec hWf_keep hWg_of_gpr moveWideG moveWide_hW moveWide_hWg moveWide_hWx moveWide_kept moveWide_prog userNZCV)
open IsaWitness.Release.Export.SvebM1b (btiCases_shape)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open Forms.MoveWide KitL1

theorem movk {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.MoveWide.Fields)
    (cf : classifyForm w = some Movk.form) (enc : Movk.data.encode x = w)
    (good : Forms.MoveWide.bad x = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (moveWideG .MoveWideOp_K x (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  regForm r g _ Movk.data rfl cf _ _ _
    (Forms.MoveWide.writeResult .MoveWideOp_K x) (Forms.MoveWide.footprint x) x enc
    (btiCases_shape _ _ _ x _ _ _ (moveWide_prog .MoveWideOp_K x good) Rat)
    (moveWide_hW _ _) x.Rd.toNat (fun u => moveWideG .MoveWideOp_K x (gprVec u))
    (hWg_of_gpr _ _ _ (moveWide_hWg .MoveWideOp_K x))
    userNZCV (hWf_keep _ (fun r => (moveWide_kept _ _ r).1))
    (fun r => (moveWide_kept _ _ r).2) (moveWide_hWx _ _)

end CertiFFI.Card.Walk
end
