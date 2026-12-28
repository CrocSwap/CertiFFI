/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Adrp
open IsaWitness.Release.Export.KitL1 (addrRelU addrRelW addrRel_hK addrRel_hW addrRel_hWf_keep addrRel_hWg addrRel_hWx addrRel_prog gprVec hWf_keep hWg_of_gpr moveWideG moveWide_hW moveWide_hWg moveWide_hWx moveWide_kept moveWide_prog userNZCV)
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

open Forms.MoveWide Forms.AddressRelative KitL1

theorem movn {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.MoveWide.Fields)
    (cf : classifyForm w = some Movn.form) (enc : Movn.data.encode x = w)
    (good : Forms.MoveWide.bad x = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (moveWideG .MoveWideOp_N x (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  regForm r g _ Movn.data rfl cf _ _ _
    (Forms.MoveWide.writeResult .MoveWideOp_N x) (Forms.MoveWide.footprint x) x enc
    (btiCases_shape _ _ _ x _ _ _ (moveWide_prog .MoveWideOp_N x good) Rat)
    (moveWide_hW _ _) x.Rd.toNat (fun u => moveWideG .MoveWideOp_N x (gprVec u))
    (hWg_of_gpr _ _ _ (moveWide_hWg .MoveWideOp_N x))
    userNZCV (hWf_keep _ (fun r => (moveWide_kept _ _ r).1))
    (fun r => (moveWide_kept _ _ r).2) (moveWide_hWx _ _)

theorem adr {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Adr.Fields)
    (cf : classifyForm w = some Adr.form) (enc : Adr.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (Adr.operands x).Rd.toNat (addrRelU false (Adr.operands x) (projRegs s))
        (userNZCV (projRegs s)) :=
  regForm r g _ Adr.data rfl cf _ _ _
    (addrRelW false (Adr.operands x))
    (IsaWitness.Forms.Impl.GprResult.footprint (Adr.operands x).Rd) x enc
    (btiCases_shape _ _ _ x _ _ _ (addrRel_prog false Adr.operands x) Rat)
    (addrRel_hW false (Adr.operands x)) (Adr.operands x).Rd.toNat (addrRelU false (Adr.operands x))
    (addrRel_hWg false (Adr.operands x)) userNZCV
    (addrRel_hWf_keep false (Adr.operands x)) (addrRel_hK false (Adr.operands x))
    (addrRel_hWx false (Adr.operands x))
end CertiFFI.Card.Walk
end
