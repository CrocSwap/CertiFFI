/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.LoadAnyAddress
public import CertiFFI.Card.Entry.CallSafety.SimdConvert
public import CertiFFI.Card.Walk.BytePost

/-! Signed scalar loads, without writeback and post-index. Generated files get other files through this one: LoadAnyAddress, SimdCompare for FCMP and FCMPE, and SimdConvert for SCVTF. -/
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem stepOffsetLoadTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (j : OffsetRead) (d : BitVec (dbytes j.sz * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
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
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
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

/-- `LDRSB` post-index (`LdrsbImmPost`) lifted to `Region.Contract`. -/
theorem stepLdrsbPostTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrsbImmPost.Fields) (d : BitVec (dbytes 8 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrsbImmPost.form)
    (enc : LdrsbImmPost.encode x = w)
    (hov : LdrsbImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b (dbytes 8) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 8 (LdrsbImmPost.regsz x) true (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 8 (LdrsbImmPost.regsz x) true (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrsbImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrsbImmPost.offset x else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := ldrsbPost cur'.ready x cf enc hov d
    (loadWbView_of_atState cur' hw nr hSt addr hsp
      (by unfold dbytes Table.Width; decide)
      read (by rw [show dbytes 8 = 1 by decide]; simp [Mem.Store.isAligned, Nat.mod_one]))
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, baseVal_of_atState hSt, addr]
  · rw [r.sp, hSt.2.2.1, baseVal_of_atState hSt, addr]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

theorem stepLdrsbPost {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrsbImmPost.Fields) (d : BitVec (dbytes 8 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrsbImmPost.form)
    (enc : LdrsbImmPost.encode x = w)
    (hov : LdrsbImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b (dbytes 8) d) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 8 (LdrsbImmPost.regsz x) true (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 8 (LdrsbImmPost.regsz x) true (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrsbImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrsbImmPost.offset x else sp) fl V) :=
  Timed.forget (stepLdrsbPostTimed good det x d mem nextMem hw nr hnext cf enc hov addr hsp read)

/-- `LDRSH` post-index (`LdrshImmPost`) lifted to `Region.Contract`. -/
theorem stepLdrshPostTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrshImmPost.Fields) (d : BitVec (dbytes 16 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrshImmPost.form)
    (enc : LdrshImmPost.encode x = w)
    (hov : LdrshImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes 16))
    (read : ReadOK s₀ V b (dbytes 16) d)
    (al : Mem.Store.isAligned b (dbytes 16) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 16 (LdrshImmPost.regsz x) true (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 16 (LdrshImmPost.regsz x) true (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrshImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrshImmPost.offset x else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := ldrshPost cur'.ready x cf enc hov d
    (loadWbView_of_atState cur' hw nr hSt addr hsp sz read al)
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, baseVal_of_atState hSt, addr]
  · rw [r.sp, hSt.2.2.1, baseVal_of_atState hSt, addr]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

theorem stepLdrshPost {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrshImmPost.Fields) (d : BitVec (dbytes 16 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrshImmPost.form)
    (enc : LdrshImmPost.encode x = w)
    (hov : LdrshImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes 16))
    (read : ReadOK s₀ V b (dbytes 16) d)
    (al : Mem.Store.isAligned b (dbytes 16) = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 16 (LdrshImmPost.regsz x) true (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 16 (LdrshImmPost.regsz x) true (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrshImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrshImmPost.offset x else sp) fl V) :=
  Timed.forget (stepLdrshPostTimed good det x d mem nextMem hw nr hnext cf enc hov addr hsp sz read al)

/-- `LDRSW` post-index (`LdrswImmPost`) lifted to `Region.Contract`. -/
theorem stepLdrswPostTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrswImmPost.Fields) (d : BitVec (dbytes 32 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrswImmPost.form)
    (enc : LdrswImmPost.encode x = w)
    (hov : LdrswImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes 32))
    (read : ReadOK s₀ V b (dbytes 32) d)
    (al : Mem.Store.isAligned b (dbytes 32) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 32 (LdrswImmPost.regsz x) true (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 32 (LdrswImmPost.regsz x) true (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrswImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrswImmPost.offset x else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := ldrswPost cur'.ready x cf enc hov d
    (loadWbView_of_atState cur' hw nr hSt addr hsp sz read al)
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, baseVal_of_atState hSt, addr]
  · rw [r.sp, hSt.2.2.1, baseVal_of_atState hSt, addr]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

theorem stepLdrswPost {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrswImmPost.Fields) (d : BitVec (dbytes 32 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrswImmPost.form)
    (enc : LdrswImmPost.encode x = w)
    (hov : LdrswImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes 32))
    (read : ReadOK s₀ V b (dbytes 32) d)
    (al : Mem.Store.isAligned b (dbytes 32) = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 32 (LdrswImmPost.regsz x) true (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 32 (LdrswImmPost.regsz x) true (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrswImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrswImmPost.offset x else sp) fl V) :=
  Timed.forget (stepLdrswPostTimed good det x d mem nextMem hw nr hnext cf enc hov addr hsp sz read al)

end CertiFFI.Card.Walk.OpStep
end
