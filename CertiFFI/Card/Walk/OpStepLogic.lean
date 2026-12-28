/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep

open IsaWitness.Release.Export.KitL1 (extraKept_writeX64S flagWrite_hW flagWrite_kept gprVec hWf_keep hWg_of_gpr logical_cases logical_hWf_keep logical_hWgA logical_hWx onGpr userNZCV writeX64_gprA writeX64_kept)
open IsaWitness.Release.Export.SvebM1b (btiCases_shape)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
/-! `REV16` (the bytes of each 16-bit part in the opposite order) and `EON` (exclusive or with the inverted operand),
and steps for them, `RBIT`, `ANDS` and `SMULH`. `ExtrRev` and `LogicalShift` have the other forms. -/
namespace CertiFFI.Card.Walk
section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
open KitL1
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

private theorem rev16_onGpr (shape : Forms.Reversal.Byte.Shape) (rn : BitVec 5) (r : Regs) :
    Forms.Reversal.Byte.value shape rn r = Forms.Reversal.Byte.value shape rn (onGpr r.gpr) := by
  cases shape <;> rfl

theorem rev16 {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Reversal.Rev16.Fields)
    (cf : classifyForm w = some Forms.Reversal.Rev16.form)
    (enc : Forms.Reversal.Rev16.data.encode x = w)
    (shape : Forms.Reversal.Byte.Shape)
    (hshape : (Forms.Reversal.Rev16.operands x).shape = some shape) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (Forms.Reversal.Byte.value shape x.Rn (onGpr (gprVec (projRegs s))))
        (userNZCV (projRegs s)) := by
  refine regForm r g _ Forms.Reversal.Rev16.data rfl cf
    Forms.Reversal.Rev16.form.seeIndex [] Forms.Reversal.Byte.sites
    (fun reg => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd
      (Forms.Reversal.Byte.value shape x.Rn reg) reg)
    (IsaWitness.Forms.Impl.GprResult.footprint x.Rd) x enc ?_
    (fun reg => flagWrite_hW false _ _ 0#4 reg) x.Rd.toNat
    (fun u => Forms.Reversal.Byte.value shape x.Rn (onGpr (gprVec u)))
    (hWg_of_gpr _ _ (fun g => Forms.Reversal.Byte.value shape x.Rn (onGpr g))
      (fun reg => by rw [rev16_onGpr, writeX64_gprA]))
    userNZCV
    (hWf_keep _ (fun reg => (writeX64_kept _ _ reg).1))
    (fun reg => (writeX64_kept _ _ reg).2)
    (fun reg => extraKept_writeX64S _ _ reg)
  exact btiCases_shape _ _ _ x _ _ _ (by
    simp only [Forms.Reversal.Byte.execSpec, Forms.Reversal.Byte.execProg, hshape]
    rfl) Rat

open Forms.LogicalShift in
theorem eonReg {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Eon.Fields)
    (cf : classifyForm w = some Eon.form) (enc : Eon.data.encode x = w)
    (good : bad (Eon.operands x) = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (Eon.operands x).Rd.toNat
        (logicalValue .LogicalOp_EOR true (Eon.operands x) s) (userNZCV (projRegs s)) :=
  regForm r g _ Eon.data rfl cf _ _ _
    (writeResult .LogicalOp_EOR true false (Eon.operands x))
    (footprint false (Eon.operands x)) x enc
    (logical_cases .LogicalOp_EOR true false Eon.operands x _ _ good Rat)
    (fun r => flagWrite_hW _ _ _ _ r) (Eon.operands x).Rd.toNat
    (fun u => (result .LogicalOp_EOR true (Eon.operands x) (onGpr (gprVec u))).1)
    (hWg_of_gpr _ _ (fun g => (result .LogicalOp_EOR true (Eon.operands x) (onGpr g)).1)
      (logical_hWgA .LogicalOp_EOR true false (Eon.operands x)))
    userNZCV (logical_hWf_keep .LogicalOp_EOR true (Eon.operands x))
    (fun r => flagWrite_kept _ _ _ _ r) (logical_hWx .LogicalOp_EOR true false (Eon.operands x))

end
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
theorem stepSmulhTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Smulh.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Smulh.form)
    (enc : Multiply.Smulh.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Smulh.op x) (Multiply.Smulh.operands x) g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := smulh cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSmulh {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Smulh.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Smulh.form)
    (enc : Multiply.Smulh.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Smulh.op x) (Multiply.Smulh.operands x) g)) sp fl V) :=
  Timed.forget (stepSmulhTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepEonRegTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Eon.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Eon.form)
    (enc : LogicalShift.Eon.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Eon.operands x) = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Eon.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_EOR true (LogicalShift.Eon.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := eonReg cur.ready (regGuardOf cur hw nr) x cf enc hgood
    simp only [logicalValue, gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepEonReg {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LogicalShift.Eon.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalShift.Eon.form)
    (enc : LogicalShift.Eon.data.encode x = w)
    (hgood : LogicalShift.bad (LogicalShift.Eon.operands x) = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (LogicalShift.Eon.operands x).Rd.toNat
        (LogicalShift.result .LogicalOp_EOR true (LogicalShift.Eon.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1)
        sp fl V) :=
  Timed.forget (stepEonRegTimed good det x mem nextMem hw nr hnext cf enc hgood)

theorem stepRbitTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Reversal.Rbit.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Reversal.Rbit.form)
    (enc : Reversal.Rbit.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (Reversal.Bit.result (Reversal.Rbit.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := rbit cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepRev16Timed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Reversal.Rev16.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Reversal.Rev16.form)
    (enc : Reversal.Rev16.data.encode x = w)
    (shape : Reversal.Byte.Shape)
    (hshape : (Reversal.Rev16.operands x).shape = some shape) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (Reversal.Byte.value shape x.Rn (IsaWitness.Release.Export.KitL1.onGpr g)))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := rev16 cur.ready (regGuardOf cur hw nr) x cf enc shape hshape
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAndsImmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalImm.Ands.form)
    (enc : LogicalImm.Ands.data.encode x = w)
    (noReject : LogicalImm.rejectsBeforeBti x = false)
    (hww : LogicalImm.wrongWidth x = false)
    (hm : (LogicalImm.masks x).isSome = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND x.Rn ((LogicalImm.masks x).get hm).1 g) 64))
        sp (some (LogicalImm.flags (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND x.Rn ((LogicalImm.masks x).get hm).1 g))) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := andsImm cur.ready (regGuardOf cur hw nr) x cf enc noReject hww hm
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

end CertiFFI.Card.Walk.OpStep
