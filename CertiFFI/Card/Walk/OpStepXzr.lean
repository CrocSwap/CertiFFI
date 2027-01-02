/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.LoadXzr

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
set_option autoImplicit false

/-- LDR into WZR or XZR still requires all read permissions.
The update at index 31 leaves the vector of 31 registers unchanged. -/
theorem stepLdrUXzrTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrImmU.Fields) (d : BitVec (dbytes (LdrImmU.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmU.form)
    (enc : LdrImmU.encode x = w)
    (rt : x.Rt.toNat = 31)
    (addr : baseOf g sp x.Rn + LdrImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrImmU.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrImmU.dsz x)) d)
    (al : Mem.Store.isAligned b (dbytes (LdrImmU.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun _ _ cur hSt =>
    ldrXzr cur.ready x cf enc rt d (loadView_of_atState cur hw nr hSt addr hsp sz read al)

end CertiFFI.Card.Walk.OpStep
end
