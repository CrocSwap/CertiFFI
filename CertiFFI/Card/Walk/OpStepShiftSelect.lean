/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep

open IsaWitness.Release.Export.KitL1 (extraKept_writeX64S flagWrite_hW gprVec hWf_keep hWg_of_gpr onGpr userNZCV writeX64_gprA writeX64_kept)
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

private theorem lslv_onGpr (x : Forms.VariableShift.Operands) (r : Regs) :
    Forms.VariableShift.result .ShiftType_LSL x r =
      Forms.VariableShift.result .ShiftType_LSL x (onGpr r.gpr) := by
  simp only [Forms.VariableShift.result]
  rfl

theorem lslv {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.VariableShift.Lslv.Fields)
    (cf : classifyForm w = some Forms.VariableShift.Lslv.form)
    (enc : Forms.VariableShift.Lslv.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (Forms.VariableShift.result .ShiftType_LSL (Forms.VariableShift.Lslv.operands x)
          (onGpr (gprVec (projRegs s))))
        (userNZCV (projRegs s)) := by
  refine regForm r g _ Forms.VariableShift.Lslv.data rfl cf
    Forms.VariableShift.Lslv.form.seeIndex [] []
    (fun reg => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd
      (Forms.VariableShift.result .ShiftType_LSL (Forms.VariableShift.Lslv.operands x) reg) reg)
    (IsaWitness.Forms.Impl.GprResult.footprint x.Rd) x enc ?_
    (fun reg => flagWrite_hW false _ _ 0#4 reg) x.Rd.toNat
    (fun u => Forms.VariableShift.result .ShiftType_LSL (Forms.VariableShift.Lslv.operands x)
      (onGpr (gprVec u)))
    (hWg_of_gpr _ _ (fun g => Forms.VariableShift.result .ShiftType_LSL
      (Forms.VariableShift.Lslv.operands x) (onGpr g))
      (fun reg => by rw [lslv_onGpr, writeX64_gprA]))
    userNZCV
    (hWf_keep _ (fun reg => (writeX64_kept _ _ reg).1))
    (fun reg => (writeX64_kept _ _ reg).2)
    (fun reg => extraKept_writeX64S _ _ reg)
  exact btiCases_shape _ _ _ x _ _ _ rfl Rat

private theorem asrv_onGpr (x : Forms.VariableShift.Operands) (r : Regs) :
    Forms.VariableShift.result .ShiftType_ASR x r =
      Forms.VariableShift.result .ShiftType_ASR x (onGpr r.gpr) := by
  simp only [Forms.VariableShift.result]
  rfl

theorem asrv {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.VariableShift.Asrv.Fields)
    (cf : classifyForm w = some Forms.VariableShift.Asrv.form)
    (enc : Forms.VariableShift.Asrv.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (Forms.VariableShift.result .ShiftType_ASR (Forms.VariableShift.Asrv.operands x)
          (onGpr (gprVec (projRegs s))))
        (userNZCV (projRegs s)) := by
  refine regForm r g _ Forms.VariableShift.Asrv.data rfl cf
    Forms.VariableShift.Asrv.form.seeIndex [] []
    (fun reg => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd
      (Forms.VariableShift.result .ShiftType_ASR (Forms.VariableShift.Asrv.operands x) reg) reg)
    (IsaWitness.Forms.Impl.GprResult.footprint x.Rd) x enc ?_
    (fun reg => flagWrite_hW false _ _ 0#4 reg) x.Rd.toNat
    (fun u => Forms.VariableShift.result .ShiftType_ASR (Forms.VariableShift.Asrv.operands x)
      (onGpr (gprVec u)))
    (hWg_of_gpr _ _ (fun g => Forms.VariableShift.result .ShiftType_ASR
      (Forms.VariableShift.Asrv.operands x) (onGpr g))
      (fun reg => by rw [asrv_onGpr, writeX64_gprA]))
    userNZCV
    (hWf_keep _ (fun reg => (writeX64_kept _ _ reg).1))
    (fun reg => (writeX64_kept _ _ reg).2)
    (fun reg => extraKept_writeX64S _ _ reg)
  exact btiCases_shape _ _ _ x _ _ _ rfl Rat

private theorem rorv_onGpr (x : Forms.VariableShift.Operands) (r : Regs) :
    Forms.VariableShift.result .ShiftType_ROR x r =
      Forms.VariableShift.result .ShiftType_ROR x (onGpr r.gpr) := by
  simp only [Forms.VariableShift.result]
  rfl

theorem rorv {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.VariableShift.Rorv.Fields)
    (cf : classifyForm w = some Forms.VariableShift.Rorv.form)
    (enc : Forms.VariableShift.Rorv.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (Forms.VariableShift.result .ShiftType_ROR (Forms.VariableShift.Rorv.operands x)
          (onGpr (gprVec (projRegs s))))
        (userNZCV (projRegs s)) := by
  refine regForm r g _ Forms.VariableShift.Rorv.data rfl cf
    Forms.VariableShift.Rorv.form.seeIndex [] []
    (fun reg => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd
      (Forms.VariableShift.result .ShiftType_ROR (Forms.VariableShift.Rorv.operands x) reg) reg)
    (IsaWitness.Forms.Impl.GprResult.footprint x.Rd) x enc ?_
    (fun reg => flagWrite_hW false _ _ 0#4 reg) x.Rd.toNat
    (fun u => Forms.VariableShift.result .ShiftType_ROR (Forms.VariableShift.Rorv.operands x)
      (onGpr (gprVec u)))
    (hWg_of_gpr _ _ (fun g => Forms.VariableShift.result .ShiftType_ROR
      (Forms.VariableShift.Rorv.operands x) (onGpr g))
      (fun reg => by rw [rorv_onGpr, writeX64_gprA]))
    userNZCV
    (hWf_keep _ (fun reg => (writeX64_kept _ _ reg).1))
    (fun reg => (writeX64_kept _ _ reg).2)
    (fun reg => extraKept_writeX64S _ _ reg)
  exact btiCases_shape _ _ _ x _ _ _ rfl Rat

end CertiFFI.Card.Walk

namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem stepCsnegTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : Conditional.Csneg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.Csneg.form)
    (enc : Conditional.Csneg.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ (g.setIfInBounds (Conditional.Csneg.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.selectU true true (Conditional.Csneg.operands x) (snapRegs pc g sp fl))) sp (some fl) V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := csneg cur.ready (regGuardOf cur hw nr) x cf enc
    rw [selectU_of_atState (pc := pc) cur.ready.el hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepLslvTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : VariableShift.Lslv.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some VariableShift.Lslv.form)
    (enc : VariableShift.Lslv.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (VariableShift.result .ShiftType_LSL (VariableShift.Lslv.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := lslv cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAsrvTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : VariableShift.Asrv.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some VariableShift.Asrv.form)
    (enc : VariableShift.Asrv.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (VariableShift.result .ShiftType_ASR (VariableShift.Asrv.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := asrv cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepRorvTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : VariableShift.Rorv.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some VariableShift.Rorv.form)
    (enc : VariableShift.Rorv.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (VariableShift.result .ShiftType_ROR (VariableShift.Rorv.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := rorv cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

end CertiFFI.Card.Walk.OpStep
end
