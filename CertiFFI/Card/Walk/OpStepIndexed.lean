/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.BytePost
public import CertiFFI.Card.Walk.RegOffset
public import CertiFFI.Card.Walk.IndexedLoad

/-! Register-offset and unscaled transfers without writeback.
The effective address is evaluated before any destination register is changed. -/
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
open KitLoadReg
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem stepLdrbRegTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrbReg.Fields) (d : BitVec (dbytes (LdrbReg.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrbReg.form)
    (enc : LdrbReg.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (opt : x.opt = 3#3) (scale : x.S = 0#1)
    (rn : x.Rn.toNat ≠ 31) (rm : x.Rm.toNat < 31)
    (addr : baseOf g sp x.Rn + IsaWitness.Release.Export.KitL1.rd64G x.Rm g = b)
    (read : ReadOK s₀ V b (dbytes (LdrbReg.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrbReg.dsz x) (LdrbReg.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    have sh : LdrbReg.shiftOf x = 0 :=
      congrArg (fun bit : BitVec 1 => if bit = 1#1 then (0 : Nat) else 0) scale
    have offset : regOff x.Rm (AddSubExtend.kind x.opt) (LdrbReg.shiftOf x) (seeReset s).regs =
        IsaWitness.Release.Export.KitL1.rd64G x.Rm g := by
      rw [opt, sh, regOff_lsl0, ← hSt.2.1]
      rfl
    obtain ⟨t, hc, hel, lp⟩ := ldrbReg cur.ready x cf enc (by rw [opt]; decide) rn rt
        (Nat.ne_of_lt rm) d cur.bt (by
      rw [offset]
      exact loadView_of_atState cur hw nr hSt addr (fun h => (rn h).elim)
        (by unfold LdrbReg.dsz dbytes Table.Width; decide)
        read (by
          rw [show dbytes (LdrbReg.dsz x) = 1 by unfold LdrbReg.dsz dbytes; decide]
          simp [Mem.Store.isAligned, Nat.mod_one]))
    exact ⟨t, hc, hel, lp.toLoad⟩

theorem stepLdrbReg {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrbReg.Fields) (d : BitVec (dbytes (LdrbReg.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrbReg.form)
    (enc : LdrbReg.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (opt : x.opt = 3#3) (scale : x.S = 0#1)
    (rn : x.Rn.toNat ≠ 31) (rm : x.Rm.toNat < 31)
    (addr : baseOf g sp x.Rn + IsaWitness.Release.Export.KitL1.rd64G x.Rm g = b)
    (read : ReadOK s₀ V b (dbytes (LdrbReg.dsz x)) d) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrbReg.dsz x) (LdrbReg.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  Timed.forget (stepLdrbRegTimed good det x d mem nextMem hw nr hnext cf enc rt opt scale rn rm addr read)

/-- `STRB` register-offset (`StrbReg`) lifted to `Region.Timed`. -/
theorem stepStrbRegTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrbReg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrbReg.form)
    (enc : StrbReg.encode x = w)
    (_rt : x.Rt.toNat ≠ 31)
    (opt : x.opt = 3#3) (scale : x.S = 0#1)
    (rn : x.Rn.toNat ≠ 31) (_rm : x.Rm.toNat < 31)
    (addr : baseOf g sp x.Rn + IsaWitness.Release.Export.KitL1.rd64G x.Rm g = b)
    (wr : WriteOK E s₀ b (dbytes (StrbReg.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrbReg.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrbReg.dsz x) * 8)
          (storeData (StrbReg.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (IsaWitness.Release.Export.KitL1.rd64G x.Rm s.regs.gpr) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + IsaWitness.Release.Export.KitL1.rd64G x.Rm s.regs.gpr = b
      rw [baseVal_of_atState hSt, hSt.2.1, addr]
    obtain ⟨t, hc, hel, wp⟩ := strbReg cur.ready x cf enc opt scale rn
      (writeGuard_of_atState cur hw nr hSt hva (fun h => (rn h).elim)
        (by unfold StrbReg.dsz dbytes Table.Width; decide)
        wr.access (by
          rw [show dbytes (StrbReg.dsz x) = 1 by unfold StrbReg.dsz dbytes; decide]
          simp [Mem.Store.isAligned, Nat.mod_one]))
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepStrbReg {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrbReg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrbReg.form)
    (enc : StrbReg.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (opt : x.opt = 3#3) (scale : x.S = 0#1)
    (rn : x.Rn.toNat ≠ 31) (rm : x.Rm.toNat < 31)
    (addr : baseOf g sp x.Rn + IsaWitness.Release.Export.KitL1.rd64G x.Rm g = b)
    (wr : WriteOK E s₀ b (dbytes (StrbReg.dsz x))) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrbReg.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrbReg.dsz x) * 8)
          (storeData (StrbReg.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStrbRegTimed good det x mem nextMem hw nr hnext cf enc rt opt scale rn rm addr wr)

theorem stepLdrbRegExtTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrbReg.Fields) (d : BitVec (dbytes (LdrbReg.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrbReg.form)
    (enc : LdrbReg.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (opt : x.opt.getLsbD 1 = true)
    (rn : x.Rn.toNat ≠ 31) (rm : x.Rm.toNat < 31)
    (addr : baseOf g sp x.Rn + indexOffset x.Rm x.opt (LdrbReg.shiftOf x) g = b)
    (read : ReadOK s₀ V b (dbytes (LdrbReg.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrbReg.dsz x) (LdrbReg.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    have offset : regOff x.Rm (AddSubExtend.kind x.opt) (LdrbReg.shiftOf x) (seeReset s).regs =
        indexOffset x.Rm x.opt (LdrbReg.shiftOf x) g := by
      rw [← hSt.2.1]
      rfl
    obtain ⟨t, hc, hel, lp⟩ := ldrbReg cur.ready x cf enc opt rn rt
        (Nat.ne_of_lt rm) d cur.bt (by
      rw [offset]
      exact loadView_of_atState cur hw nr hSt addr (fun h => (rn h).elim)
        (by unfold LdrbReg.dsz dbytes Table.Width; decide)
        read (by
          rw [show dbytes (LdrbReg.dsz x) = 1 by unfold LdrbReg.dsz dbytes; decide]
          simp [Mem.Store.isAligned, Nat.mod_one]))
    exact ⟨t, hc, hel, lp.toLoad⟩

theorem stepLdrbRegExt {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrbReg.Fields) (d : BitVec (dbytes (LdrbReg.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrbReg.form)
    (enc : LdrbReg.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (opt : x.opt.getLsbD 1 = true)
    (rn : x.Rn.toNat ≠ 31) (rm : x.Rm.toNat < 31)
    (addr : baseOf g sp x.Rn + indexOffset x.Rm x.opt (LdrbReg.shiftOf x) g = b)
    (read : ReadOK s₀ V b (dbytes (LdrbReg.dsz x)) d) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrbReg.dsz x) (LdrbReg.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  Timed.forget (stepLdrbRegExtTimed good det x d mem nextMem hw nr hnext cf enc rt opt rn rm addr read)

theorem stepStrbRegExtTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrbReg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrbReg.form)
    (enc : StrbReg.encode x = w)
    (opt : x.opt.getLsbD 1 = true)
    (hsp : stackOK sp x.Rn)
    (addr : baseOf g sp x.Rn + indexOffset x.Rm x.opt (StrbReg.shiftOf x) g = b)
    (wr : WriteOK E s₀ b (dbytes (StrbReg.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrbReg.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrbReg.dsz x) * 8)
          (storeData (StrbReg.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (indexOffset x.Rm x.opt (StrbReg.shiftOf x) s.regs.gpr) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + indexOffset x.Rm x.opt (StrbReg.shiftOf x) s.regs.gpr = b
      rw [baseVal_of_atState hSt, hSt.2.1, addr]
    obtain ⟨t, hc, hel, wp⟩ := strbRegExt cur.ready x cf enc opt
      (writeGuard_of_atState cur hw nr hSt hva hsp
        (by unfold StrbReg.dsz dbytes Table.Width; decide)
        wr.access (by
          rw [show dbytes (StrbReg.dsz x) = 1 by unfold StrbReg.dsz dbytes; decide]
          simp [Mem.Store.isAligned, Nat.mod_one]))
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepStrbRegExt {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrbReg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrbReg.form)
    (enc : StrbReg.encode x = w)
    (opt : x.opt.getLsbD 1 = true)
    (hsp : stackOK sp x.Rn)
    (addr : baseOf g sp x.Rn + indexOffset x.Rm x.opt (StrbReg.shiftOf x) g = b)
    (wr : WriteOK E s₀ b (dbytes (StrbReg.dsz x))) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrbReg.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrbReg.dsz x) * 8)
          (storeData (StrbReg.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStrbRegExtTimed good det x mem nextMem hw nr hnext cf enc opt hsp addr wr)

theorem stepStrRegTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrReg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrReg.form)
    (enc : StrReg.encode x = w)
    (opt : x.opt.getLsbD 1 = true)
    (hsp : stackOK sp x.Rn)
    (addr : baseOf g sp x.Rn + indexOffset x.Rm x.opt (StrReg.shiftOf x) g = b)
    (sz : Table.Width (dbytes (StrReg.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrReg.dsz x)) = true)
    (wr : WriteOK E s₀ b (dbytes (StrReg.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrReg.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrReg.dsz x) * 8)
          (storeData (StrReg.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (indexOffset x.Rm x.opt (StrReg.shiftOf x) s.regs.gpr) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + indexOffset x.Rm x.opt (StrReg.shiftOf x) s.regs.gpr = b
      rw [baseVal_of_atState hSt, hSt.2.1, addr]
    obtain ⟨t, hc, hel, wp⟩ := strReg cur.ready x cf enc opt
      (writeGuard_of_atState cur hw nr hSt hva hsp sz wr.access al)
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepStrReg {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrReg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrReg.form)
    (enc : StrReg.encode x = w)
    (opt : x.opt.getLsbD 1 = true)
    (hsp : stackOK sp x.Rn)
    (addr : baseOf g sp x.Rn + indexOffset x.Rm x.opt (StrReg.shiftOf x) g = b)
    (sz : Table.Width (dbytes (StrReg.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrReg.dsz x)) = true)
    (wr : WriteOK E s₀ b (dbytes (StrReg.dsz x))) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrReg.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrReg.dsz x) * 8)
          (storeData (StrReg.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStrRegTimed good det x mem nextMem hw nr hnext cf enc opt hsp addr sz al wr)

theorem stepStrhRegTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrhReg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrhReg.form)
    (enc : StrhReg.encode x = w)
    (opt : x.opt.getLsbD 1 = true)
    (hsp : stackOK sp x.Rn)
    (addr : baseOf g sp x.Rn + indexOffset x.Rm x.opt (StrhReg.shiftOf x) g = b)
    (sz : Table.Width (dbytes (StrhReg.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrhReg.dsz x)) = true)
    (wr : WriteOK E s₀ b (dbytes (StrhReg.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrhReg.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrhReg.dsz x) * 8)
          (storeData (StrhReg.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (indexOffset x.Rm x.opt (StrhReg.shiftOf x) s.regs.gpr) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + indexOffset x.Rm x.opt (StrhReg.shiftOf x) s.regs.gpr = b
      rw [baseVal_of_atState hSt, hSt.2.1, addr]
    obtain ⟨t, hc, hel, wp⟩ := strhReg cur.ready x cf enc opt
      (writeGuard_of_atState cur hw nr hSt hva hsp sz wr.access al)
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepStrhReg {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrhReg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrhReg.form)
    (enc : StrhReg.encode x = w)
    (opt : x.opt.getLsbD 1 = true)
    (hsp : stackOK sp x.Rn)
    (addr : baseOf g sp x.Rn + indexOffset x.Rm x.opt (StrhReg.shiftOf x) g = b)
    (sz : Table.Width (dbytes (StrhReg.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrhReg.dsz x)) = true)
    (wr : WriteOK E s₀ b (dbytes (StrhReg.dsz x))) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrhReg.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrhReg.dsz x) * 8)
          (storeData (StrhReg.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStrhRegTimed good det x mem nextMem hw nr hnext cf enc opt hsp addr sz al wr)

theorem stepIndexedLoadTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (j : IndexedRead) (d : BitVec (dbytes j.sz * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some j.form) (enc : j.data.encode j.x = w)
    (opt : j.opt.getLsbD 1 = true) (hsp : stackOK sp j.rn)
    (addr : baseOf g sp j.rn + indexOffset j.rm j.opt j.shift g = b)
    (sz : Table.Width (dbytes j.sz)) (al : Mem.Store.isAligned b (dbytes j.sz) = true)
    (read : ReadOK s₀ V b (dbytes j.sz) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds j.rt.toNat
        (loadVal j.sz j.rs j.sg (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    refine indexedLoad cur.ready j.data j.hdata cf j.x enc j.sz j.rs j.sg j.rn j.rt j.rm
      j.opt j.shift j.ks (j.shape opt) d cur.bt ?_
    rw [hSt.2.1]
    exact loadView_of_atState cur hw nr hSt addr hsp sz read al

theorem stepIndexedLoad {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (j : IndexedRead) (d : BitVec (dbytes j.sz * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some j.form) (enc : j.data.encode j.x = w)
    (opt : j.opt.getLsbD 1 = true) (hsp : stackOK sp j.rn)
    (addr : baseOf g sp j.rn + indexOffset j.rm j.opt j.shift g = b)
    (sz : Table.Width (dbytes j.sz)) (al : Mem.Store.isAligned b (dbytes j.sz) = true)
    (read : ReadOK s₀ V b (dbytes j.sz) d) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds j.rt.toNat
        (loadVal j.sz j.rs j.sg (Sail.BitVec.castWidth d))) sp fl V) :=
  Timed.forget (stepIndexedLoadTimed good det j d mem nextMem hw nr hnext cf enc opt hsp addr sz al read)

theorem stepSturbTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : Sturb.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Sturb.form)
    (enc : Sturb.encode x = w)
    (addr : baseOf g sp x.Rn + Sturb.offset x = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteOK E s₀ b (dbytes (Sturb.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (Sturb.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (Sturb.dsz x) * 8)
          (storeData (Sturb.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (Sturb.offset x) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Sturb.offset x = b
      rw [baseVal_of_atState hSt, addr]
    obtain ⟨t, hc, hel, wp⟩ := sturb cur.ready x cf enc
      (writeGuard_of_atState cur hw nr hSt hva hsp
        (by unfold Sturb.dsz dbytes Table.Width; decide)
        wr.access (by rw [show dbytes (Sturb.dsz x) = 1 by unfold Sturb.dsz dbytes; decide]; simp [Mem.Store.isAligned, Nat.mod_one]))
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepSturb {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : Sturb.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Sturb.form)
    (enc : Sturb.encode x = w)
    (addr : baseOf g sp x.Rn + Sturb.offset x = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteOK E s₀ b (dbytes (Sturb.dsz x))) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (Sturb.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (Sturb.dsz x) * 8)
          (storeData (Sturb.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepSturbTimed good det x mem nextMem hw nr hnext cf enc addr hsp wr)

theorem stepSturhTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : Sturh.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Sturh.form)
    (enc : Sturh.encode x = w)
    (addr : baseOf g sp x.Rn + Sturh.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (Sturh.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (Sturh.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (Sturh.dsz x)) = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (Sturh.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (Sturh.dsz x) * 8)
          (storeData (Sturh.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (Sturh.offset x) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Sturh.offset x = b
      rw [baseVal_of_atState hSt, addr]
    obtain ⟨t, hc, hel, wp⟩ := sturh cur.ready x cf enc
      (writeGuard_of_atState cur hw nr hSt hva hsp sz wr.access al)
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepSturh {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : Sturh.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Sturh.form)
    (enc : Sturh.encode x = w)
    (addr : baseOf g sp x.Rn + Sturh.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (Sturh.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (Sturh.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (Sturh.dsz x)) = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (Sturh.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (Sturh.dsz x) * 8)
          (storeData (Sturh.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepSturhTimed good det x mem nextMem hw nr hnext cf enc addr hsp sz wr al)

end CertiFFI.Card.Walk.OpStep
end
