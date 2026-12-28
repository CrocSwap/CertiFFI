/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep
public import CertiFFI.Card.Walk.LoadImm
public import CertiFFI.Card.Walk.WriteU
public import CertiFFI.Card.Walk.Unscaled
public import CertiFFI.Card.Walk.UnscaledStore
public import CertiFFI.Card.Walk.PairOff
public import CertiFFI.Card.Walk.Pair32.LdpW
public import CertiFFI.Card.Walk.WritePair
public import CertiFFI.Card.Walk.StpPre
public import CertiFFI.Card.Walk.LdpPost
public import CertiFFI.Card.Walk.LoadPost
public import CertiFFI.Card.Walk.StorePost
public import CertiFFI.Card.Walk.Read

/-! Generic `Region.Contract` single-step lifters for memory instructions (`LDR`, `STR`, `LDUR`,
`STUR`, `LDP` X, `STP` X/W, `STP` pre-index, `LDP` post-index) over `OpStep.atState` (D2936 Step 1). -/

open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left pair16 site_bti)
open IsaWitness.Release.Export.KitMem (InFoot)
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

theorem bytes_of_readOK {s₀ s : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64} {n : Nat} {d : BitVec (n * 8)}
    (hSt : atState s₀ g sp fl V s) (read : ReadOK s₀ V b n d) :
    ∀ j < n, el0ReadByte? (seeReset s) (b + BitVec.ofNat 64 j) = some (d.extractLsb' (8 * j) 8) := by
  intro j hj
  rw [hSt.2.2.2.2 _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)]
  · exact read.bytes j hj
  have bound := read.low
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem loadNormalView_of_atState {code : Text} {s₀ s : State} {pc : BitVec 64} {w : BitVec 32}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    {see : Int} {dsz : Nat} {rn : BitVec 5} {off b : BitVec 64}
    {d : BitVec (dbytes dsz * 8)}
    (cur : Cursor code s pc w) (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hSt : atState s₀ g sp fl V s)
    (addr : baseOf g sp rn + off = b) (hsp : stackOK sp rn)
    (sz : Table.Width (dbytes dsz)) (read : ReadOK s₀ V b (dbytes dsz) d) :
    LoadNormalView s w see dsz rn off d := by
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, ?_, cur.sep,
    by rw [hSt.2.2.1]; exact hsp, sz,
    by rw [baseVal_of_atState hSt, addr]; exact bytes_of_readOK hSt read,
    by rw [baseVal_of_atState hSt, addr]; exact fun j hj => hSt.1.normal (read.normal j hj),
    by rw [baseVal_of_atState hSt, addr]; exact read.low⟩
  rintro u ⟨f, draw, reach⟩
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  exact site_bti IsaWitness.Export.S4.s4_fetchInstr see B.H reach cur.bt

theorem loadView_of_atState {code : Text} {s₀ s : State} {pc : BitVec 64} {w : BitVec 32}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    {see : Int} {dsz : Nat} {rn : BitVec 5} {off b : BitVec 64}
    {d : BitVec (dbytes dsz * 8)}
    (cur : Cursor code s pc w) (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hSt : atState s₀ g sp fl V s)
    (addr : baseOf g sp rn + off = b) (hsp : stackOK sp rn)
    (sz : Table.Width (dbytes dsz)) (read : ReadOK s₀ V b (dbytes dsz) d)
    (al : Mem.Store.isAligned b (dbytes dsz) = true) :
    LoadView s w see dsz rn off d := by
  have h : LoadNormalView s w see dsz rn off d := loadNormalView_of_atState cur hw nr hSt addr hsp sz read
  exact ⟨h.nr, h.av, h.bti, h.sep, h.sp, h.size, h.bytes, h.normal, h.low,
    by rw [baseVal_of_atState hSt, addr]; exact al⟩

theorem writeGuard_of_atState {code : Text} {s₀ s : State} {pc : BitVec 64} {w : BitVec 32}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    {rn : BitVec 5} {v b : BitVec 64} {n : Nat}
    (cur : Cursor code s pc w) (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hSt : atState s₀ g sp fl V s)
    (addr : v = b) (hsp : stackOK sp rn) (sz : Table.Width n)
    (access : StoreAccess s₀ b n) (al : Mem.Store.isAligned b n = true) :
    WriteGuard s w rn v n := by
  subst v
  have ok := access.carry hSt.1
  exact ⟨nr, formAvoidsOkPL_append_left hw.av, cur.bt, cur.small, cur.sep,
    ok.alias, by rw [hSt.2.2.1]; exact hsp, ok.wr, al, sz, ok.low⟩

theorem ldpView_of_atState {code : Text} {s₀ s : State} {pc : BitVec 64} {w : BitVec 32}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    {b lo hi : BitVec 64}
    (cur : Cursor code s pc w) (hSt : atState s₀ g sp fl V s)
    (read : ReadOK s₀ V b 16 (pair16 lo hi)) :
    LineCert.LdpView b lo hi (seeReset s) :=
  ⟨cur.sep, bytes_of_readOK hSt read, fun j hj => hSt.1.normal (read.normal j hj), read.low⟩

/-! ## Concrete Memory `Op` → `Region.Contract` wrappers -/

theorem stepLdrhUTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrhImmU.Fields) (d : BitVec (dbytes (LdrhImmU.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrhImmU.form)
    (enc : LdrhImmU.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdrhImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrhImmU.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrhImmU.dsz x)) d)
    (al : Mem.Store.isAligned b (dbytes (LdrhImmU.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrhImmU.dsz x) (LdrhImmU.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun _ _ cur hSt =>
    ldrh cur.ready x cf enc rt d (loadView_of_atState cur hw nr hSt addr hsp sz read al)

theorem stepLdrUNormalTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrImmU.Fields) (d : BitVec (dbytes (LdrImmU.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmU.form)
    (enc : LdrImmU.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdrImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrImmU.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrImmU.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun _ _ cur hSt =>
    ldrNormal cur.ready x cf enc rt d (loadNormalView_of_atState cur hw nr hSt addr hsp sz read)

theorem stepLdrUTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrImmU.Fields) (d : BitVec (dbytes (LdrImmU.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmU.form)
    (enc : LdrImmU.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdrImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrImmU.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrImmU.dsz x)) d)
    (_al : Mem.Store.isAligned b (dbytes (LdrImmU.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  stepLdrUNormalTimed good det x d mem nextMem hw nr hnext cf enc rt addr hsp sz read

theorem stepLdrU {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrImmU.Fields) (d : BitVec (dbytes (LdrImmU.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmU.form)
    (enc : LdrImmU.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdrImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrImmU.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrImmU.dsz x)) d)
    (al : Mem.Store.isAligned b (dbytes (LdrImmU.dsz x)) = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  Timed.forget (stepLdrUTimed good det x d mem nextMem hw nr hnext cf enc rt addr hsp sz read al)

theorem stepLdurTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : Ldur.Fields) (d : BitVec (dbytes (Ldur.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Ldur.form)
    (enc : Ldur.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + Ldur.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (Ldur.dsz x)))
    (read : ReadOK s₀ V b (dbytes (Ldur.dsz x)) d)
    (al : Mem.Store.isAligned b (dbytes (Ldur.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (Ldur.dsz x) (Ldur.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun _ _ cur hSt =>
    ldur cur.ready x cf enc rt cur.bt d (loadView_of_atState cur hw nr hSt addr hsp sz read al)

theorem stepLdur {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : Ldur.Fields) (d : BitVec (dbytes (Ldur.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Ldur.form)
    (enc : Ldur.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + Ldur.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (Ldur.dsz x)))
    (read : ReadOK s₀ V b (dbytes (Ldur.dsz x)) d)
    (al : Mem.Store.isAligned b (dbytes (Ldur.dsz x)) = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (Ldur.dsz x) (Ldur.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  Timed.forget (stepLdurTimed good det x d mem nextMem hw nr hnext cf enc rt addr hsp sz read al)

theorem stepStrhUTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrhImmU.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrhImmU.form)
    (enc : StrhImmU.encode x = w)
    (addr : baseOf g sp x.Rn + StrhImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (StrhImmU.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (StrhImmU.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrhImmU.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrhImmU.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrhImmU.dsz x) * 8)
          (storeData (StrhImmU.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (StrhImmU.offset x) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StrhImmU.offset x = b
      rw [baseVal_of_atState hSt, addr]
    obtain ⟨t, hc, hel, wp⟩ := strhU cur.ready x cf enc
      (writeGuard_of_atState cur hw nr hSt hva hsp sz wr.access al)
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepStrUTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrImmU.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrImmU.form)
    (enc : StrImmU.encode x = w)
    (addr : baseOf g sp x.Rn + StrImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (StrImmU.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (StrImmU.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrImmU.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrImmU.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrImmU.dsz x) * 8)
          (storeData (StrImmU.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (StrImmU.offset x) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StrImmU.offset x = b
      rw [baseVal_of_atState hSt, addr]
    obtain ⟨t, hc, hel, wp⟩ := strU cur.ready x cf enc
      (writeGuard_of_atState cur hw nr hSt hva hsp sz wr.access al)
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepStrU {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrImmU.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrImmU.form)
    (enc : StrImmU.encode x = w)
    (addr : baseOf g sp x.Rn + StrImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (StrImmU.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (StrImmU.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrImmU.dsz x)) = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrImmU.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrImmU.dsz x) * 8)
          (storeData (StrImmU.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStrUTimed good det x mem nextMem hw nr hnext cf enc addr hsp sz wr al)

theorem stepSturTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : Stur.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Stur.form)
    (enc : Stur.encode x = w)
    (addr : baseOf g sp x.Rn + Stur.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (Stur.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (Stur.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (Stur.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (Stur.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (Stur.dsz x) * 8)
          (storeData (Stur.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (Stur.offset x) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Stur.offset x = b
      rw [baseVal_of_atState hSt, addr]
    obtain ⟨t, hc, hel, wp⟩ := stur cur.ready x cf enc
      (writeGuard_of_atState cur hw nr hSt hva hsp sz wr.access al)
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepStur {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : Stur.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Stur.form)
    (enc : Stur.encode x = w)
    (addr : baseOf g sp x.Rn + Stur.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (Stur.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (Stur.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (Stur.dsz x)) = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (Stur.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (Stur.dsz x) * 8)
          (storeData (Stur.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepSturTimed good det x mem nextMem hw nr hnext cf enc addr hsp sz wr al)

theorem stepLdpXTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b lo hi : BitVec 64}
    (x : LdpOffset.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpOffset.form)
    (enc : LdpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false)
    (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdpOffset.offset x = b)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b 16 (pair16 lo hi)) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ ((g.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi) sp fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := pairOff (x := x) (lo := lo) (hi := hi) cur'.ready
    ⟨cf, enc, sf, ov, rt, rt2, nr, formAvoidsOkPL_append_left hw.av, cur'.bt,
      by rw [hSt.2.2.1]; exact hsp,
      by rw [baseVal_of_atState hSt, addr]; exact ldpView_of_atState cur' hSt read⟩
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_, ?_, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · rw [r.sp, hSt.2.2.1]
  · exact flagsMatch_of_eq hSt.2.2.2.1
      r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

theorem stepLdpX {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b lo hi : BitVec 64}
    (x : LdpOffset.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpOffset.form)
    (enc : LdpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false)
    (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdpOffset.offset x = b)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b 16 (pair16 lo hi)) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ ((g.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi) sp fl V) :=
  Timed.forget (stepLdpXTimed good det x mem nextMem hw nr hnext cf enc sf ov rt rt2 addr hsp read)

theorem ldpWView_of_atState {code : Text} {s₀ s : State} {pc : BitVec 64} {w : BitVec 32}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    {b : BitVec 64} {lo hi : BitVec 32}
    (cur : Cursor code s pc w) (hSt : atState s₀ g sp fl V s)
    (read : ReadOK s₀ V b 8 (Pair32.pair8 lo hi)) :
    Pair32.LdpWView b lo hi (seeReset s) :=
  ⟨cur.sep, bytes_of_readOK hSt read, fun j hj => hSt.1.normal (read.normal j hj), read.low⟩

theorem stepLdpWTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64} {lo hi : BitVec 32}
    (x : LdpOffset.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpOffset.form)
    (enc : LdpOffset.encode x = w)
    (sf : x.sf = 0#1) (ov : LdpOffset.ovLDP x = false)
    (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdpOffset.offset x = b)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b 8 (Pair32.pair8 lo hi)) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ ((g.setIfInBounds x.Rt.toNat (Sail.BitVec.zeroExtend lo 64)).setIfInBounds
        x.Rt2.toNat (Sail.BitVec.zeroExtend hi 64)) sp fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := Pair32.pairOffW (x := x) (lo := lo) (hi := hi) cur'.ready
    ⟨cf, enc, sf, ov, rt, rt2, nr, formAvoidsOkPL_append_left hw.av, cur'.bt,
      by rw [hSt.2.2.1]; exact hsp,
      by rw [baseVal_of_atState hSt, addr]; exact ldpWView_of_atState cur' hSt read⟩
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · rw [r.sp, hSt.2.2.1]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

theorem stepLdpW {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64} {lo hi : BitVec 32}
    (x : LdpOffset.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpOffset.form)
    (enc : LdpOffset.encode x = w)
    (sf : x.sf = 0#1) (ov : LdpOffset.ovLDP x = false)
    (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdpOffset.offset x = b)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b 8 (Pair32.pair8 lo hi)) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ ((g.setIfInBounds x.Rt.toNat (Sail.BitVec.zeroExtend lo 64)).setIfInBounds
        x.Rt2.toNat (Sail.BitVec.zeroExtend hi 64)) sp fl V) :=
  Timed.forget (stepLdpWTimed good det x mem nextMem hw nr hnext cf enc sf ov rt rt2 addr hsp read)

theorem stepStpX {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StpOffset.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StpOffset.form)
    (enc : StpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (addr : baseOf g sp x.Rn + StpOffset.offset x = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteOK E s₀ b 16)
    (al : Mem.Store.isAligned b 16 = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b 16 (fun j =>
        (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
          (storeData 64 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hva : pairVa x s = b := by unfold pairVa; rw [baseVal_of_atState hSt, addr]
  obtain ⟨t, _, _, r, hfl⟩ := stpOffF cur'.ready x cf enc sf ov
    (writeGuard_of_atState cur' hw nr hSt hva hsp (.inr (.inr (.inr (.inr rfl)))) wr.access al)
  rw [hva, storeData_of_atState hSt, storeData_of_atState hSt] at r
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec r.frame wr.inW
  refine ⟨1, t, run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 hfl.1 hfl.2.1 hfl.2.2.1 hfl.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · rw [r.sp, hSt.2.2.1]
  · exact patch_bytes_of_store wr.access.low hSt.2.2.2.2 r.bytes r.frame

theorem stepStpW {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StpOffset.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StpOffset.form)
    (enc : StpOffset.encode x = w)
    (sf : x.sf = 0#1) (ov : StpOffset.ovST x = false)
    (addr : baseOf g sp x.Rn + StpOffset.offset x = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteOK E s₀ b 8)
    (al : Mem.Store.isAligned b 8 = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b 8 (fun j =>
        (IsaWitness.Release.Export.KitStp.stpLEW (storeData 32 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
          (storeData 32 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hva : pairVa x s = b := by unfold pairVa; rw [baseVal_of_atState hSt, addr]
  obtain ⟨t, _, _, r, hfl⟩ := stpOffWF cur'.ready x cf enc sf ov
    (writeGuard_of_atState cur' hw nr hSt hva hsp (.inr (.inr (.inr (.inl rfl)))) wr.access al)
  rw [hva, storeData_of_atState hSt, storeData_of_atState hSt] at r
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec r.frame wr.inW
  refine ⟨1, t, run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 hfl.1 hfl.2.1 hfl.2.2.1 hfl.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · rw [r.sp, hSt.2.2.1]
  · exact patch_bytes_of_store wr.access.low hSt.2.2.2.2 r.bytes r.frame

theorem stepStpPreTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StpPre.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StpPre.form)
    (enc : StpPre.encode x = w)
    (sf : x.sf = 1#1) (ov : StpPre.ovST x = false) (stack : x.Rn = 31#5)
    (addr : sp + StpPre.offset x = b)
    (hsp : (sp != ArmFull.Functions.Align_bits sp 16) = false)
    (wr : WriteOK E s₀ b 16)
    (al : Mem.Store.isAligned b 16 = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g b none (patch V b 16 (fun j =>
        (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
          (storeData 64 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hva : pairAddr s x = b := by
    unfold pairAddr
    rw [baseVal_of_atState hSt, baseOf, stack]
    exact addr
  have ok := wr.access.carry hSt.1
  obtain ⟨t, _, _, r⟩ := stpPre cur'.ready (x := x)
    ⟨cf, enc, sf, ov, stack, nr, formAvoidsOkPL_append_left hw.av, cur'.bt, cur'.small,
      cur'.sep, by rw [hva]; exact ok.alias, by rw [hSt.2.2.1]; exact hsp,
      by rw [hva]; exact ok.wr, by rw [hva]; exact al, by rw [hva]; exact ok.low⟩
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  have hsp' : t.regs.SP_EL0 = b := by rw [r.sp, hva]
  have hfr : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot b 16 q →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q := by
    intro q hq hnot; exact r.frame q hq (by rw [hva]; exact hnot)
  have hby : ∀ j < 16, el0ReadByte? t (b + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
        (storeData 64 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8) := by
    intro j hj
    have hb := r.bytes j hj
    rw [hva, storeData_of_atState hSt, storeData_of_atState hSt] at hb
    exact hb
  obtain ⟨run, hAt'⟩ := stepWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec hfr wr.inW
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, hsp', trivial, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · exact patch_bytes_of_store wr.access.low hSt.2.2.2.2 hby hfr

theorem stepStpPre {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StpPre.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StpPre.form)
    (enc : StpPre.encode x = w)
    (sf : x.sf = 1#1) (ov : StpPre.ovST x = false) (stack : x.Rn = 31#5)
    (addr : sp + StpPre.offset x = b)
    (hsp : (sp != ArmFull.Functions.Align_bits sp 16) = false)
    (wr : WriteOK E s₀ b 16)
    (al : Mem.Store.isAligned b 16 = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g b none (patch V b 16 (fun j =>
        (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
          (storeData 64 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStpPreTimed good det x mem nextMem hw nr hnext cf enc sf ov stack addr hsp wr al)

theorem stepLdpPostFlagsTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {lo hi : BitVec 64}
    (x : LdpPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpPost.form)
    (enc : LdpPost.encode x = w)
    (sf : x.sf = 1#1) (wb : LdpPost.ovWB x = false) (ov : LdpPost.ovLDP x = false)
    (stack : x.Rn = 31#5) (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    (hsp : (sp != ArmFull.Functions.Align_bits sp 16) = false)
    (read : ReadOK s₀ V sp 16 (pair16 lo hi)) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ ((g.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi)
        (sp + LdpPost.offset x) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := ldpPost cur'.ready (x := x) (lo := lo) (hi := hi)
    ⟨cf, enc, sf, wb, ov, stack, rt, rt2, nr, formAvoidsOkPL_append_left hw.av, cur'.bt,
      cur'.small, by rw [hSt.2.2.1]; exact hsp, by rw [hSt.2.2.1]; exact ldpView_of_atState cur' hSt read⟩
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · rw [r.sp, hSt.2.2.1]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

theorem stepLdpPostFlags {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {lo hi : BitVec 64}
    (x : LdpPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpPost.form)
    (enc : LdpPost.encode x = w)
    (sf : x.sf = 1#1) (wb : LdpPost.ovWB x = false) (ov : LdpPost.ovLDP x = false)
    (stack : x.Rn = 31#5) (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    (hsp : (sp != ArmFull.Functions.Align_bits sp 16) = false)
    (read : ReadOK s₀ V sp 16 (pair16 lo hi)) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ ((g.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi)
        (sp + LdpPost.offset x) fl V) :=
  Timed.forget (stepLdpPostFlagsTimed good det x mem nextMem hw nr hnext cf enc sf wb ov stack rt rt2 hsp read)

theorem stepLdpPostTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {lo hi : BitVec 64}
    (x : LdpPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpPost.form)
    (enc : LdpPost.encode x = w)
    (sf : x.sf = 1#1) (wb : LdpPost.ovWB x = false) (ov : LdpPost.ovLDP x = false)
    (stack : x.Rn = 31#5) (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    (hsp : (sp != ArmFull.Functions.Align_bits sp 16) = false)
    (read : ReadOK s₀ V sp 16 (pair16 lo hi)) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ ((g.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi)
        (sp + LdpPost.offset x) none V) := by
  intro s atS P
  obtain ⟨t, path, run, atT, h⟩ := stepLdpPostFlagsTimed
    good det x mem nextMem hw nr hnext cf enc sf wb ov stack rt rt2 hsp read s atS P
  exact ⟨t, path, run, atT, h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩

theorem stepLdpPost {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {lo hi : BitVec 64}
    (x : LdpPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpPost.form)
    (enc : LdpPost.encode x = w)
    (sf : x.sf = 1#1) (wb : LdpPost.ovWB x = false) (ov : LdpPost.ovLDP x = false)
    (stack : x.Rn = 31#5) (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    (hsp : (sp != ArmFull.Functions.Align_bits sp 16) = false)
    (read : ReadOK s₀ V sp 16 (pair16 lo hi)) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ ((g.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi)
        (sp + LdpPost.offset x) none V) :=
  Timed.forget (stepLdpPostTimed good det x mem nextMem hw nr hnext cf enc sf wb ov stack rt rt2 hsp read)

private theorem ldrPost_shape (x : LdrImmPost.Fields)
    (hov : LdrImmPost.overlap x = false) (real : Type) [Sail.SailReal real] :
    ∀ c ∈ LdrImmPost.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        LdrImmPost.form.seeIndex [4465, 4466, 4467]
        (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464
          (LdrImmPost.dsz x) (LdrImmPost.regsz x) false x.Rn x.Rt
          (LdrImmPost.offset x) true true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdrImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, IsaWitness.Release.Export.KitLoadPost.loadWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdrImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, IsaWitness.Release.Export.KitLoadPost.loadWbProg]⟩
  · cases hc2

private theorem strPost_shape (x : StrImmPost.Fields)
    (hov : StrImmPost.overlap x = false) (real : Type) [Sail.SailReal real] :
    ∀ c ∈ StrImmPost.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        StrImmPost.form.seeIndex [4519, 4520, 4521]
        (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464
          (StrImmPost.dsz x) x.Rn x.Rt (StrImmPost.offset x) true true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, IsaWitness.Release.Export.KitStorePost.storeWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, IsaWitness.Release.Export.KitStorePost.storeWbProg]⟩
  · cases hc2

theorem loadWbView_of_atState {code : Text} {s₀ s : State} {pc : BitVec 64} {w : BitVec 32}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    {see : Int} {dsz : Nat} {rn : BitVec 5} {b : BitVec 64}
    {d : BitVec (dbytes dsz * 8)}
    (cur : Cursor code s pc w) (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hSt : atState s₀ g sp fl V s)
    (addr : baseOf g sp rn = b) (hsp : stackOK sp rn)
    (sz : Table.Width (dbytes dsz)) (read : ReadOK s₀ V b (dbytes dsz) d)
    (al : Mem.Store.isAligned b (dbytes dsz) = true) :
    LoadWbView s w see dsz rn (IsaWitness.Release.Export.KitLdpPost.baseVal rn s.regs) d := by
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, ?_, cur.sep,
    by rw [hSt.2.2.1]; exact hsp, sz,
    by rw [baseVal_of_atState hSt, addr]; exact bytes_of_readOK hSt read,
    by rw [baseVal_of_atState hSt, addr]; exact fun j hj => hSt.1.normal (read.normal j hj),
    by rw [baseVal_of_atState hSt, addr]; exact read.low,
    by rw [baseVal_of_atState hSt, addr]; exact al⟩
  rintro u ⟨f, draw, reach⟩
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  exact site_bti IsaWitness.Export.S4.s4_fetchInstr see B.H reach cur.bt

theorem stepLdrPost {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrImmPost.Fields) (d : BitVec (dbytes (LdrImmPost.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmPost.form)
    (enc : LdrImmPost.encode x = w)
    (hov : LdrImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrImmPost.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrImmPost.dsz x)) d)
    (al : Mem.Store.isAligned b (dbytes (LdrImmPost.dsz x)) = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal (LdrImmPost.dsz x) (LdrImmPost.regsz x) false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal (LdrImmPost.dsz x) (LdrImmPost.regsz x) false (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrImmPost.offset x else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := loadWb cur'.ready LdrImmPost.data rfl cf x enc
    LdrImmPost.form.seeIndex [4465, 4466, 4467] 4463 4464
    (LdrImmPost.dsz x) (LdrImmPost.regsz x) false x.Rn x.Rt (LdrImmPost.offset x) true true
    (ldrPost_shape x hov Rat) d (loadWbView_of_atState cur' hw nr hSt addr hsp sz read al)
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec (fun q hq => r.frame q hq)
  refine ⟨1, t, run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1, baseVal_of_atState hSt, addr]
  · rw [r.sp, hSt.2.2.1, baseVal_of_atState hSt, addr]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q hq.low]
    exact hSt.2.2.2.2 q hq

theorem stepStrPostTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrImmPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrImmPost.form)
    (enc : StrImmPost.encode x = w)
    (hov : StrImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (StrImmPost.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (StrImmPost.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrImmPost.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g else g.setIfInBounds x.Rn.toNat (b + StrImmPost.offset x))
        (if x.Rn.toNat = 31 then b + StrImmPost.offset x else sp) fl
        (patch V b (dbytes (StrImmPost.dsz x))
          (fun j => (Sail.BitVec.castWidth (m := dbytes (StrImmPost.dsz x) * 8)
            (storeData (StrImmPost.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs = b := by rw [baseVal_of_atState hSt, addr]
  obtain ⟨t, _, _, r⟩ := storeWb cur'.ready StrImmPost.data rfl cf x enc
    StrImmPost.form.seeIndex [4519, 4520, 4521] 4463 4464
    (StrImmPost.dsz x) x.Rn x.Rt (StrImmPost.offset x) true true
    (strPost_shape x hov Rat)
    (writeGuard_of_atState cur' hw nr hSt hva hsp sz wr.access al)
  rw [hva, storeData_of_atState hSt] at r
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec r.frame wr.inW
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · rw [r.sp, hSt.2.2.1]
  · exact patch_bytes_of_store wr.access.low hSt.2.2.2.2 r.bytes r.frame

theorem stepStrPost {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrImmPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrImmPost.form)
    (enc : StrImmPost.encode x = w)
    (hov : StrImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (StrImmPost.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (StrImmPost.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrImmPost.dsz x)) = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g else g.setIfInBounds x.Rn.toNat (b + StrImmPost.offset x))
        (if x.Rn.toNat = 31 then b + StrImmPost.offset x else sp) fl
        (patch V b (dbytes (StrImmPost.dsz x))
          (fun j => (Sail.BitVec.castWidth (m := dbytes (StrImmPost.dsz x) * 8)
            (storeData (StrImmPost.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStrPostTimed good det x mem nextMem hw nr hnext cf enc hov addr hsp sz wr al)

/-- `STP Xt1, Xt2, [Xn|SP, #imm]` with 8-byte alignment (D2955: Sail normal-memory half-aligned
path via `WritePair.stpOffHalfF`), preserving NZCV flags. -/
theorem stepStpXHalfTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StpOffset.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StpOffset.form)
    (enc : StpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (addr : baseOf g sp x.Rn + StpOffset.offset x = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteNormalOK E s₀ b 16)
    (al : Mem.Store.isAligned b 8 = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b 16 (fun j =>
        (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
          (storeData 64 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hva : pairVa x s = b := by unfold pairVa; rw [baseVal_of_atState hSt, addr]
  have acc := wr.access.carry hSt.1
  have hg : WriteHalfGuard s w' x.Rn (pairVa x s) (pbytes2 64) :=
    { nr := nr, av := formAvoidsOkPL_append_left hw.av, bt := cur'.bt,
      oa := cur'.small, sep := cur'.sep,
      na := by rw [hva]; exact acc.alias,
      sp := by rw [hSt.2.2.1]; exact hsp,
      wr := by rw [hva]; exact acc.wr,
      normal := by rw [hva]; exact fun j hj => hSt.1.normal (wr.normal j hj),
      al := by rw [hva]; exact al,
      low := by rw [hva]; exact acc.low }
  obtain ⟨t, _, _, r, hfl⟩ := stpOffHalfF cur'.ready x cf enc sf ov hg
  rw [hva, storeData_of_atState hSt, storeData_of_atState hSt] at r
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec r.frame wr.inW
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 hfl.1 hfl.2.1 hfl.2.2.1 hfl.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · rw [r.sp, hSt.2.2.1]
  · exact patch_bytes_of_store wr.access.low hSt.2.2.2.2 r.bytes r.frame

theorem stepStpXHalf {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StpOffset.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StpOffset.form)
    (enc : StpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (addr : baseOf g sp x.Rn + StpOffset.offset x = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteNormalOK E s₀ b 16)
    (al : Mem.Store.isAligned b 8 = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b 16 (fun j =>
        (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
          (storeData 64 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStpXHalfTimed good det x mem nextMem hw nr hnext cf enc sf ov addr hsp wr al)

/-- Build `LoadWbNormal` from `atState` + `ReadOK` (D2955: no alignment requirement). -/
theorem loadWbNormal_of_atState {code : Text} {s₀ s : State} {pc : BitVec 64} {w : BitVec 32}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    {see : Int} {dsz : Nat} {rn : BitVec 5} {b : BitVec 64}
    {d : BitVec (dbytes dsz * 8)}
    (cur : Cursor code s pc w) (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hSt : atState s₀ g sp fl V s)
    (addr : baseOf g sp rn = b) (hsp : stackOK sp rn)
    (sz : Table.Width (dbytes dsz)) (read : ReadOK s₀ V b (dbytes dsz) d) :
    LoadWbNormal s w see dsz rn (IsaWitness.Release.Export.KitLdpPost.baseVal rn s.regs) d := by
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, ?_, cur.sep,
    by rw [hSt.2.2.1]; exact hsp, sz,
    by rw [baseVal_of_atState hSt, addr]; exact bytes_of_readOK hSt read,
    by rw [baseVal_of_atState hSt, addr]; exact fun j hj => hSt.1.normal (read.normal j hj),
    by rw [baseVal_of_atState hSt, addr]; exact read.low⟩
  rintro u ⟨f, draw, reach⟩
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  exact site_bti IsaWitness.Export.S4.s4_fetchInstr see B.H reach cur.bt

/-- `LDR` post-index (`LdrImmPost`) without alignment requirement (D2955: normal-leaf path via
`LoadPost.loadWbNormal`), retaining `stepLdrPost` as the aligned special case. -/
theorem stepLdrPostNormalTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrImmPost.Fields) (d : BitVec (dbytes (LdrImmPost.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmPost.form)
    (enc : LdrImmPost.encode x = w)
    (hov : LdrImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrImmPost.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrImmPost.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal (LdrImmPost.dsz x) (LdrImmPost.regsz x) false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal (LdrImmPost.dsz x) (LdrImmPost.regsz x) false (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrImmPost.offset x else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := loadWbNormal cur'.ready LdrImmPost.data rfl cf x enc
    LdrImmPost.form.seeIndex [4465, 4466, 4467] 4463 4464
    (LdrImmPost.dsz x) (LdrImmPost.regsz x) false x.Rn x.Rt (LdrImmPost.offset x) true true
    (ldrPost_shape x hov Rat) d (loadWbNormal_of_atState cur' hw nr hSt addr hsp sz read)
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

theorem stepLdrPostNormal {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrImmPost.Fields) (d : BitVec (dbytes (LdrImmPost.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmPost.form)
    (enc : LdrImmPost.encode x = w)
    (hov : LdrImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrImmPost.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrImmPost.dsz x)) d) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal (LdrImmPost.dsz x) (LdrImmPost.regsz x) false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal (LdrImmPost.dsz x) (LdrImmPost.regsz x) false (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrImmPost.offset x else sp) fl V) :=
  Timed.forget (stepLdrPostNormalTimed good det x d mem nextMem hw nr hnext cf enc hov addr hsp sz read)

/-- `LDRB` unsigned-offset (`LdrbImmU`) lifted to `Region.Contract`. -/
theorem stepLdrbUTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrbImmU.Fields) (d : BitVec (dbytes (LdrbImmU.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrbImmU.form)
    (enc : LdrbImmU.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdrbImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b (dbytes (LdrbImmU.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrbImmU.dsz x) (LdrbImmU.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun _ _ cur hSt =>
    ldrb cur.ready x cf enc rt d
      (loadView_of_atState cur hw nr hSt addr hsp
        (by unfold LdrbImmU.dsz dbytes Table.Width; decide)
        read (by rw [show dbytes (LdrbImmU.dsz x) = 1 by unfold LdrbImmU.dsz dbytes; decide]; simp [Mem.Store.isAligned, Nat.mod_one]))

theorem stepLdrbU {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrbImmU.Fields) (d : BitVec (dbytes (LdrbImmU.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrbImmU.form)
    (enc : LdrbImmU.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdrbImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b (dbytes (LdrbImmU.dsz x)) d) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrbImmU.dsz x) (LdrbImmU.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  Timed.forget (stepLdrbUTimed good det x d mem nextMem hw nr hnext cf enc rt addr hsp read)

/-- `STRB` unsigned-offset (`StrbImmU`) lifted to `Region.Contract`. -/
theorem stepStrbUTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrbImmU.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrbImmU.form)
    (enc : StrbImmU.encode x = w)
    (addr : baseOf g sp x.Rn + StrbImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteOK E s₀ b (dbytes (StrbImmU.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrbImmU.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrbImmU.dsz x) * 8)
          (storeData (StrbImmU.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (StrbImmU.offset x) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StrbImmU.offset x = b
      rw [baseVal_of_atState hSt, addr]
    obtain ⟨t, hc, hel, wp⟩ := strbU cur.ready x cf enc
      (writeGuard_of_atState cur hw nr hSt hva hsp
        (by unfold StrbImmU.dsz dbytes Table.Width; decide)
        wr.access (by rw [show dbytes (StrbImmU.dsz x) = 1 by unfold StrbImmU.dsz dbytes; decide]; simp [Mem.Store.isAligned, Nat.mod_one]))
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepStrbU {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrbImmU.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrbImmU.form)
    (enc : StrbImmU.encode x = w)
    (addr : baseOf g sp x.Rn + StrbImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteOK E s₀ b (dbytes (StrbImmU.dsz x))) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrbImmU.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrbImmU.dsz x) * 8)
          (storeData (StrbImmU.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStrbUTimed good det x mem nextMem hw nr hnext cf enc addr hsp wr)

/-- `LDRB` post-index (`LdrbImmPost`) lifted to `Region.Contract`. -/
theorem stepLdrbPostTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrbImmPost.Fields) (d : BitVec (dbytes 8 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrbImmPost.form)
    (enc : LdrbImmPost.encode x = w)
    (hov : LdrbImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b (dbytes 8) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 8 32 false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 8 32 false (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrbImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrbImmPost.offset x else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := ldrbPost cur'.ready x cf enc hov d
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

theorem stepLdrbPost {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrbImmPost.Fields) (d : BitVec (dbytes 8 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrbImmPost.form)
    (enc : LdrbImmPost.encode x = w)
    (hov : LdrbImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (read : ReadOK s₀ V b (dbytes 8) d) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 8 32 false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 8 32 false (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrbImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrbImmPost.offset x else sp) fl V) :=
  Timed.forget (stepLdrbPostTimed good det x d mem nextMem hw nr hnext cf enc hov addr hsp read)

/-- `LDRH` post-index (`LdrhImmPost`) lifted to `Region.Contract`. -/
theorem stepLdrhPostTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrhImmPost.Fields) (d : BitVec (dbytes 16 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrhImmPost.form)
    (enc : LdrhImmPost.encode x = w)
    (hov : LdrhImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes 16))
    (read : ReadOK s₀ V b (dbytes 16) d)
    (al : Mem.Store.isAligned b (dbytes 16) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 16 32 false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 16 32 false (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrhImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrhImmPost.offset x else sp) fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, r⟩ := ldrhPost cur'.ready x cf enc hov d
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

theorem stepLdrhPost {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrhImmPost.Fields) (d : BitVec (dbytes 16 * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrhImmPost.form)
    (enc : LdrhImmPost.encode x = w)
    (hov : LdrhImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes 16))
    (read : ReadOK s₀ V b (dbytes 16) d)
    (al : Mem.Store.isAligned b (dbytes 16) = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal 16 32 false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal 16 32 false (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrhImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrhImmPost.offset x else sp) fl V) :=
  Timed.forget (stepLdrhPostTimed good det x d mem nextMem hw nr hnext cf enc hov addr hsp sz read al)

/-- `STRB` post-index (`StrbImmPost`) lifted to `Region.Contract`. -/
theorem stepStrbPostTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrbImmPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrbImmPost.form)
    (enc : StrbImmPost.encode x = w)
    (hov : StrbImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteOK E s₀ b (dbytes 8)) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g else g.setIfInBounds x.Rn.toNat (b + StrbImmPost.offset x))
        (if x.Rn.toNat = 31 then b + StrbImmPost.offset x else sp) fl
        (patch V b (dbytes 8)
          (fun j => (Sail.BitVec.castWidth (m := dbytes 8 * 8)
            (storeData 8 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs = b := by rw [baseVal_of_atState hSt, addr]
  obtain ⟨t, _, _, r⟩ := strbPost cur'.ready x cf enc hov
    (writeGuard_of_atState cur' hw nr hSt hva hsp
      (by unfold dbytes Table.Width; decide)
      wr.access (by rw [show dbytes 8 = 1 by decide]; simp [Mem.Store.isAligned, Nat.mod_one]))
  rw [hva, storeData_of_atState hSt] at r
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec r.frame wr.inW
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 r.flags.1 r.flags.2.1 r.flags.2.2.1 r.flags.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · rw [r.sp, hSt.2.2.1]
  · exact patch_bytes_of_store wr.access.low hSt.2.2.2.2 r.bytes r.frame

theorem stepStrbPost {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrbImmPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrbImmPost.form)
    (enc : StrbImmPost.encode x = w)
    (hov : StrbImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteOK E s₀ b (dbytes 8)) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g else g.setIfInBounds x.Rn.toNat (b + StrbImmPost.offset x))
        (if x.Rn.toNat = 31 then b + StrbImmPost.offset x else sp) fl
        (patch V b (dbytes 8)
          (fun j => (Sail.BitVec.castWidth (m := dbytes 8 * 8)
            (storeData 8 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStrbPostTimed good det x mem nextMem hw nr hnext cf enc hov addr hsp wr)

/-- `STP Wt1, Wt2, [Xn|SP, #imm]` with 4-byte alignment (D2955: Sail normal-memory half-aligned
path via `WritePair.stpOffWHalfF`), preserving NZCV flags. -/
theorem stepStpWHalfTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StpOffset.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StpOffset.form)
    (enc : StpOffset.encode x = w)
    (sf : x.sf = 0#1) (ov : StpOffset.ovST x = false)
    (addr : baseOf g sp x.Rn + StpOffset.offset x = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteNormalOK E s₀ b 8)
    (al : Mem.Store.isAligned b 4 = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b 8 (fun j =>
        (IsaWitness.Release.Export.KitStp.stpLEW (storeData 32 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
          (storeData 32 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hva : pairVa x s = b := by unfold pairVa; rw [baseVal_of_atState hSt, addr]
  have acc := wr.access.carry hSt.1
  have hg : WriteHalfGuard s w' x.Rn (pairVa x s) (pbytes2 32) :=
    { nr := nr, av := formAvoidsOkPL_append_left hw.av, bt := cur'.bt,
      oa := cur'.small, sep := cur'.sep,
      na := by rw [hva]; exact acc.alias,
      sp := by rw [hSt.2.2.1]; exact hsp,
      wr := by rw [hva]; exact acc.wr,
      normal := by rw [hva]; exact fun j hj => hSt.1.normal (wr.normal j hj),
      al := by rw [hva]; exact al,
      low := by rw [hva]; exact acc.low }
  obtain ⟨t, _, _, r, hfl⟩ := stpOffWHalfF cur'.ready x cf enc sf ov hg
  rw [hva, storeData_of_atState hSt, storeData_of_atState hSt] at r
  have hp : t.regs._PC = nextPC := by rw [r.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepWrite good mem nextMem atPC cur' hw r.cycle hp
    r.extra r.vec r.frame wr.inW
  refine ⟨t, .succ r.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 hfl.1 hfl.2.1 hfl.2.2.1 hfl.2.2.2, ?_⟩
  · rw [r.gpr, hSt.2.1]
  · rw [r.sp, hSt.2.2.1]
  · exact patch_bytes_of_store wr.access.low hSt.2.2.2.2 r.bytes r.frame

theorem stepStpWHalf {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StpOffset.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StpOffset.form)
    (enc : StpOffset.encode x = w)
    (sf : x.sf = 0#1) (ov : StpOffset.ovST x = false)
    (addr : baseOf g sp x.Rn + StpOffset.offset x = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteNormalOK E s₀ b 8)
    (al : Mem.Store.isAligned b 4 = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b 8 (fun j =>
        (IsaWitness.Release.Export.KitStp.stpLEW (storeData 32 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
          (storeData 32 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStpWHalfTimed good det x mem nextMem hw nr hnext cf enc sf ov addr hsp wr al)

end CertiFFI.Card.Walk.OpStep
end
