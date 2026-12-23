/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.BytePost

/-! Signed scalar loads without writeback. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes pbytes2 storeData loadVal)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
set_option autoImplicit false
attribute [local instance] SveV1Closed.step_StepFacts

theorem stepOffsetLoadTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (j : OffsetRead) (d : BitVec (dbytes j.sz * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some j.form)
    (enc : j.data.encode j.x = w)
    (addr : baseOf g sp j.rn + j.off = b)
    (hsp : stackOK sp j.rn)
    (sz : Table.Width (dbytes j.sz))
    (read : ReadOK s₀ V b (dbytes j.sz) d)
    (al : Mem.Store.isAligned b (dbytes j.sz) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds j.rt.toNat
        (loadVal j.sz j.rs j.signed (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun _ _ cur hSt =>
    loadOffset cur.ready j cf enc cur.bt d (loadView_of_atState cur hw nr hSt addr hsp sz read al)

theorem stepOffsetLoad {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (j : OffsetRead) (d : BitVec (dbytes j.sz * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some j.form)
    (enc : j.data.encode j.x = w)
    (addr : baseOf g sp j.rn + j.off = b)
    (hsp : stackOK sp j.rn)
    (sz : Table.Width (dbytes j.sz))
    (read : ReadOK s₀ V b (dbytes j.sz) d)
    (al : Mem.Store.isAligned b (dbytes j.sz) = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds j.rt.toNat
        (loadVal j.sz j.rs j.signed (Sail.BitVec.castWidth d))) sp fl V) :=
  Timed.forget (stepOffsetLoadTimed good det j d mem nextMem hw nr hnext cf enc addr hsp sz read al)

end CertiFFI.Card.Walk.OpStep
end
