/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import CertiFFI.Card.Walk.LoadReg
open IsaWitness.Release.Export.Walk (BranchOk)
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
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg

theorem ldrReg {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : LdrReg.Fields) (cf : classifyForm w = some LdrReg.form)
    (enc : LdrReg.encode x = w) (opt : x.opt.getLsbD 1 = true)
    (rn : x.Rn.toNat ≠ 31) (rt : x.Rt.toNat ≠ 31) (rm : x.Rm.toNat ≠ 31)
    (d : BitVec (dbytes (LdrReg.dsz x) * 8)) (bt : BranchOk s)
    (g : LoadView s w LdrReg.form.seeIndex (LdrReg.dsz x) x.Rn
      (regOff x.Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.opt) (LdrReg.shiftOf x) (seeReset s).regs) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      MemLoadPost s t x.Rt (loadVal (LdrReg.dsz x) (LdrReg.regsz x) false (Sail.BitVec.castWidth d)) :=
  loadReg r LdrReg.data rfl cf LdrReg.D _ [] [4548, 4549, 4550] rfl x enc
    (LdrReg.dsz x) (LdrReg.regsz x) false x.Rn x.Rt x.Rm
    (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.opt) (LdrReg.shiftOf x)
    (fun b => by unfold LdrReg.D; rw [opt]) rn rt rm d bt g

theorem ldrbReg {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : LdrbReg.Fields) (cf : classifyForm w = some LdrbReg.form)
    (enc : LdrbReg.encode x = w) (opt : x.opt.getLsbD 1 = true)
    (rn : x.Rn.toNat ≠ 31) (rt : x.Rt.toNat ≠ 31) (rm : x.Rm.toNat ≠ 31)
    (d : BitVec (dbytes (LdrbReg.dsz x) * 8)) (bt : BranchOk s)
    (g : LoadView s w LdrbReg.form.seeIndex (LdrbReg.dsz x) x.Rn
      (regOff x.Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.opt) (LdrbReg.shiftOf x) (seeReset s).regs) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      MemLoadPost s t x.Rt (loadVal (LdrbReg.dsz x) (LdrbReg.regsz x) false (Sail.BitVec.castWidth d)) :=
  loadReg r LdrbReg.data rfl cf LdrbReg.D _ [] [4551, 4552, 4553] rfl x enc
    (LdrbReg.dsz x) (LdrbReg.regsz x) false x.Rn x.Rt x.Rm
    (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.opt) (LdrbReg.shiftOf x)
    (fun b => by unfold LdrbReg.D; rw [opt]) rn rt rm d bt g

theorem ldrhReg {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : LdrhReg.Fields) (cf : classifyForm w = some LdrhReg.form)
    (enc : LdrhReg.encode x = w) (opt : x.opt.getLsbD 1 = true)
    (rn : x.Rn.toNat ≠ 31) (rt : x.Rt.toNat ≠ 31) (rm : x.Rm.toNat ≠ 31)
    (d : BitVec (dbytes (LdrhReg.dsz x) * 8)) (bt : BranchOk s)
    (g : LoadView s w LdrhReg.form.seeIndex (LdrhReg.dsz x) x.Rn
      (regOff x.Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.opt) (LdrhReg.shiftOf x) (seeReset s).regs) d) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      MemLoadPost s t x.Rt (loadVal (LdrhReg.dsz x) (LdrhReg.regsz x) false (Sail.BitVec.castWidth d)) :=
  loadReg r LdrhReg.data rfl cf LdrhReg.D _ [] [4554, 4555, 4556] rfl x enc
    (LdrhReg.dsz x) (LdrhReg.regsz x) false x.Rn x.Rt x.Rm
    (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.opt) (LdrhReg.shiftOf x)
    (fun b => by unfold LdrhReg.D; rw [opt]) rn rt rm d bt g
end CertiFFI.Card.Walk
end
