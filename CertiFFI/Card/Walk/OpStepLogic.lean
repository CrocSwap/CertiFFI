/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
attribute [local instance] SveV1Closed.step_StepFacts
theorem stepRbitTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Reversal.Rbit.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Reversal.Rbit.form)
    (enc : Reversal.Rbit.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (Reversal.Bit.result (Reversal.Rbit.operands x) (KitL1.onGpr g)))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := rbit cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAndsImmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : MaskImmediate.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LogicalImm.Ands.form)
    (enc : LogicalImm.Ands.data.encode x = w)
    (noReject : LogicalImm.rejectsBeforeBti x = false)
    (hww : LogicalImm.wrongWidth x = false)
    (hm : (LogicalImm.masks x).isSome = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND x.Rn ((LogicalImm.masks x).get hm).1 g) 64))
        sp (some (LogicalImm.flags (KitL1.logicalImmG .LogicalOp_AND x.Rn ((LogicalImm.masks x).get hm).1 g))) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := andsImm cur.ready (regGuardOf cur hw nr) x cf enc noReject hww hm
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

end CertiFFI.Card.Walk.OpStep
