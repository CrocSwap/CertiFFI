/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.RegOffset

/-! Byte transfers with an unshifted X register as index, without writeback.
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
attribute [local instance] SveV1Closed.step_StepFacts

theorem stepLdrbRegTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrbReg.Fields) (d : BitVec (dbytes (LdrbReg.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrbReg.form)
    (enc : LdrbReg.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (opt : x.opt = 3#3) (scale : x.S = 0#1)
    (rn : x.Rn.toNat ≠ 31) (rm : x.Rm.toNat < 31)
    (addr : baseOf g sp x.Rn + KitL1.rd64G x.Rm g = b)
    (read : ReadOK s₀ V b (dbytes (LdrbReg.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrbReg.dsz x) (LdrbReg.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    have sh : LdrbReg.shiftOf x = 0 :=
      congrArg (fun bit : BitVec 1 => if bit = 1#1 then (0 : Nat) else 0) scale
    have offset : regOff x.Rm (AddSubExtend.kind x.opt) (LdrbReg.shiftOf x) (seeReset s).regs =
        KitL1.rd64G x.Rm g := by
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
    (nr : CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrbReg.form)
    (enc : LdrbReg.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (opt : x.opt = 3#3) (scale : x.S = 0#1)
    (rn : x.Rn.toNat ≠ 31) (rm : x.Rm.toNat < 31)
    (addr : baseOf g sp x.Rn + KitL1.rd64G x.Rm g = b)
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
    (nr : CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrbReg.form)
    (enc : StrbReg.encode x = w)
    (_rt : x.Rt.toNat ≠ 31)
    (opt : x.opt = 3#3) (scale : x.S = 0#1)
    (rn : x.Rn.toNat ≠ 31) (_rm : x.Rm.toNat < 31)
    (addr : baseOf g sp x.Rn + KitL1.rd64G x.Rm g = b)
    (wr : WriteOK E s₀ b (dbytes (StrbReg.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrbReg.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrbReg.dsz x) * 8)
          (storeData (StrbReg.dsz x) x.Rt (KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : KitStore.storeVAB x.Rn (KitL1.rd64G x.Rm s.regs.gpr) s.regs = b := by
      change KitLdpPost.baseVal x.Rn s.regs + KitL1.rd64G x.Rm s.regs.gpr = b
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
    (nr : CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrbReg.form)
    (enc : StrbReg.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (opt : x.opt = 3#3) (scale : x.S = 0#1)
    (rn : x.Rn.toNat ≠ 31) (rm : x.Rm.toNat < 31)
    (addr : baseOf g sp x.Rn + KitL1.rd64G x.Rm g = b)
    (wr : WriteOK E s₀ b (dbytes (StrbReg.dsz x))) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrbReg.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrbReg.dsz x) * 8)
          (storeData (StrbReg.dsz x) x.Rt (KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStrbRegTimed good det x mem nextMem hw nr hnext cf enc rt opt scale rn rm addr wr)

end CertiFFI.Card.Walk.OpStep
end
