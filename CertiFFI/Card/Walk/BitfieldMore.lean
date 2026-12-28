/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import CertiFFI.Card.Rules.Release.Export.KitL1Bitfield

/-! `BFM` and `SBFM` as walker steps (the twins of `Ubfm.ubfm`). -/
open IsaWitness.Release.Export.KitL1 (bitfieldG bitfield_hW bitfield_hWg bitfield_hWx bitfield_kept gprVec hWf_keep hWg_of_gpr userNZCV)
open IsaWitness.Release.Export.SvebM1b (bitfield_prog guardedCases_shape)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open KitL1 Forms.Bitfield

theorem bfm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.MaskImmediate.Fields)
    (cf : classifyForm w = some Bfm.form)
    (enc : Bfm.data.encode x = w) (noReject : rejectsBeforeBti x = false)
    (hw : wrongFields x = false) (hm : (masks x).isSome = true) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (bitfieldG false false x ((masks x).get hm).1 ((masks x).get hm).2 (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  regForm r g _ Bfm.data rfl cf _ _ _
    (writeResult false false x ((masks x).get hm).1 ((masks x).get hm).2)
    (footprint x) x enc
    (guardedCases_shape _ _ _ _ x noReject _ _ _ (bitfield_prog false false x hw hm) Rat)
    (bitfield_hW _ _ _ _ _) x.Rd.toNat
    (fun u => bitfieldG false false x ((masks x).get hm).1 ((masks x).get hm).2 (gprVec u))
    (hWg_of_gpr _ _ _ (bitfield_hWg _ _ _ _ _))
    userNZCV (hWf_keep _ (fun r => (bitfield_kept _ _ _ _ _ r).1))
    (fun r => (bitfield_kept _ _ _ _ _ r).2) (bitfield_hWx _ _ _ _ _)

theorem sbfm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.MaskImmediate.Fields)
    (cf : classifyForm w = some Sbfm.form)
    (enc : Sbfm.data.encode x = w) (noReject : rejectsBeforeBti x = false)
    (hw : wrongFields x = false) (hm : (masks x).isSome = true) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (bitfieldG true true x ((masks x).get hm).1 ((masks x).get hm).2 (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  regForm r g _ Sbfm.data rfl cf _ _ _
    (writeResult true true x ((masks x).get hm).1 ((masks x).get hm).2)
    (footprint x) x enc
    (guardedCases_shape _ _ _ _ x noReject _ _ _ (bitfield_prog true true x hw hm) Rat)
    (bitfield_hW _ _ _ _ _) x.Rd.toNat
    (fun u => bitfieldG true true x ((masks x).get hm).1 ((masks x).get hm).2 (gprVec u))
    (hWg_of_gpr _ _ _ (bitfield_hWg _ _ _ _ _))
    userNZCV (hWf_keep _ (fun r => (bitfield_kept _ _ _ _ _ r).1))
    (fun r => (bitfield_kept _ _ _ _ _ r).2) (bitfield_hWx _ _ _ _ _)

end CertiFFI.Card.Walk
end
