/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ByteAccess
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.ByteAccess
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (storeData)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

/-- Keep the stack update and the two stored lanes under one symbolic snapshot. -/
def savePair (a : StateSnap) (x : StpPre.Fields) (b : BitVec 64) : StateSnap :=
  ⟨a.g, b, none, patch a.V b 16 (fun j =>
    (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt (IsaWitness.Release.Export.KitL1.onGpr a.g))
      (storeData 64 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩

theorem savePairTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s : State} {a : StateSnap} {b : BitVec 64} (x : StpPre.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StpPre.form)
    (enc : StpPre.encode x = w)
    (sf : x.sf = 1#1) (ov : StpPre.ovST x = false) (stack : x.Rn = 31#5)
    (addr : a.sp + StpPre.offset x = b)
    (hsp : stackOK a.sp 31)
    (wr : WriteOK E s b 16)
    (al : Mem.Store.isAligned b 16 = true) :
    Timed 1 E pc nextPC (atSnap s a) (atSnap s (savePair a x b)) :=
  stepStpPreTimed (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := b)
    good det x mem nextMem hw nr hnext cf enc sf ov stack addr (hsp rfl) wr al

end CertiFFI.Card.Entry.CallSafety.ByteAccess
end
