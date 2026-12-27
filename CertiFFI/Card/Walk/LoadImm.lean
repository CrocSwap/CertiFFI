/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import CertiFFI.Card.Walk.LoadU
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open Forms.LoadStore IsaWitness.Forms.Impl.LdstKit

theorem ldrNormal {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : LdrImmU.Fields) (cf : classifyForm w = some LdrImmU.form)
    (enc : LdrImmU.encode x = w) (rt : x.Rt.toNat ≠ 31)
    (d : BitVec (dbytes (LdrImmU.dsz x) * 8))
    (g : LoadNormalView s w LdrImmU.form.seeIndex (LdrImmU.dsz x) x.Rn (LdrImmU.offset x) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t x.Rt (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false (Sail.BitVec.castWidth d)) :=
  loadUNormal r LdrImmU.data rfl cf LdrImmU.execSpec _ _ rfl x enc (LdrImmU.dsz x) (LdrImmU.regsz x)
    false x.Rn x.Rt (LdrImmU.offset x) rfl rt d g

theorem ldr {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : LdrImmU.Fields) (cf : classifyForm w = some LdrImmU.form)
    (enc : LdrImmU.encode x = w) (rt : x.Rt.toNat ≠ 31)
    (d : BitVec (dbytes (LdrImmU.dsz x) * 8))
    (g : LoadView s w LdrImmU.form.seeIndex (LdrImmU.dsz x) x.Rn (LdrImmU.offset x) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t x.Rt (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false (Sail.BitVec.castWidth d)) :=
  ldrNormal r x cf enc rt d g.toLoadNormalView

theorem ldrb {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : LdrbImmU.Fields) (cf : classifyForm w = some LdrbImmU.form)
    (enc : LdrbImmU.encode x = w) (rt : x.Rt.toNat ≠ 31)
    (d : BitVec (dbytes (LdrbImmU.dsz x) * 8))
    (g : LoadView s w LdrbImmU.form.seeIndex (LdrbImmU.dsz x) x.Rn (LdrbImmU.offset x) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t x.Rt (loadVal (LdrbImmU.dsz x) (LdrbImmU.regsz x) false (Sail.BitVec.castWidth d)) :=
  loadU r LdrbImmU.data rfl cf LdrbImmU.execSpec _ _ rfl x enc (LdrbImmU.dsz x) (LdrbImmU.regsz x)
    false x.Rn x.Rt (LdrbImmU.offset x) rfl rt d g

theorem ldrh {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : LdrhImmU.Fields) (cf : classifyForm w = some LdrhImmU.form)
    (enc : LdrhImmU.encode x = w) (rt : x.Rt.toNat ≠ 31)
    (d : BitVec (dbytes (LdrhImmU.dsz x) * 8))
    (g : LoadView s w LdrhImmU.form.seeIndex (LdrhImmU.dsz x) x.Rn (LdrhImmU.offset x) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      LoadPost s t x.Rt (loadVal (LdrhImmU.dsz x) (LdrhImmU.regsz x) false (Sail.BitVec.castWidth d)) :=
  loadU r LdrhImmU.data rfl cf LdrhImmU.execSpec _ _ rfl x enc (LdrhImmU.dsz x) (LdrhImmU.regsz x)
    false x.Rn x.Rt (LdrhImmU.offset x) rfl rt d g
end CertiFFI.Card.Walk
end
