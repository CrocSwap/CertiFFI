/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep
public import CertiFFI.Card.Walk.Extend
public import CertiFFI.Card.Walk.ExtendedArithmetic
-- Nothing in this file uses `Divide`. Generated files import this module, and they need the division steps from here.
public import CertiFFI.Card.Walk.Divide

/-! Scalar register and PC-relative instructions. -/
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem stepAddExtendTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Add.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Add.form)
    (enc : AddSubExtend.Add.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Add.operands x) = false)
    (rn : x.Rn.toNat < 31) (rd : x.Rd.toNat < 31) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (extendedAdd (AddSubExtend.Add.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := addExtend cur.ready (regGuardOf cur hw nr) x cf enc valid rn rd
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAddExtend {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Add.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Add.form)
    (enc : AddSubExtend.Add.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Add.operands x) = false)
    (rn : x.Rn.toNat < 31) (rd : x.Rd.toNat < 31) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (extendedAdd (AddSubExtend.Add.operands x) (IsaWitness.Release.Export.KitL1.onGpr g)).1) sp fl V) :=
  Timed.forget (stepAddExtendTimed good det x mem nextMem hw nr hnext cf enc valid rn rd)

theorem stepAddExtendGprTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Add.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Add.form)
    (enc : AddSubExtend.Add.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Add.operands x) = false)
    (rd : x.Rd.toNat < 31) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (extendedValue false (AddSubExtend.Add.operands x) g sp).1) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := addExtendGpr cur.ready (regGuardOf cur hw nr) x cf enc valid rd
    rw [gprVec_of_atState hSt, show (projRegs s).sp = sp from hSt.2.2.1] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAddExtendGpr {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Add.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Add.form)
    (enc : AddSubExtend.Add.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Add.operands x) = false)
    (rd : x.Rd.toNat < 31) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (extendedValue false (AddSubExtend.Add.operands x) g sp).1) sp fl V) :=
  Timed.forget (stepAddExtendGprTimed good det x mem nextMem hw nr hnext cf enc valid rd)

theorem stepAddExtendSpTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Add.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Add.form)
    (enc : AddSubExtend.Add.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Add.operands x) = false)
    (rd : ¬ x.Rd.toNat < 31) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g (extendedValue false (AddSubExtend.Add.operands x) g sp).1 fl V) :=
  contractOfSpTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := addExtendSp cur.ready (regGuardOf cur hw nr) x cf enc valid rd
    rw [gprVec_of_atState hSt, show (projRegs s).sp = sp from hSt.2.2.1] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAddExtendSp {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Add.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Add.form)
    (enc : AddSubExtend.Add.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Add.operands x) = false)
    (rd : ¬ x.Rd.toNat < 31) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g (extendedValue false (AddSubExtend.Add.operands x) g sp).1 fl V) :=
  Timed.forget (stepAddExtendSpTimed good det x mem nextMem hw nr hnext cf enc valid rd)

theorem stepSubExtendGprTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Sub.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Sub.form)
    (enc : AddSubExtend.Sub.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Sub.operands x) = false)
    (rd : x.Rd.toNat < 31) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (extendedValue true (AddSubExtend.Sub.operands x) g sp).1) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := subExtendGpr cur.ready (regGuardOf cur hw nr) x cf enc valid rd
    rw [gprVec_of_atState hSt, show (projRegs s).sp = sp from hSt.2.2.1] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSubExtendGpr {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Sub.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Sub.form)
    (enc : AddSubExtend.Sub.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Sub.operands x) = false)
    (rd : x.Rd.toNat < 31) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (extendedValue true (AddSubExtend.Sub.operands x) g sp).1) sp fl V) :=
  Timed.forget (stepSubExtendGprTimed good det x mem nextMem hw nr hnext cf enc valid rd)

theorem stepSubExtendSpTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Sub.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Sub.form)
    (enc : AddSubExtend.Sub.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Sub.operands x) = false)
    (rd : ¬ x.Rd.toNat < 31) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g (extendedValue true (AddSubExtend.Sub.operands x) g sp).1 fl V) :=
  contractOfSpTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := subExtendSp cur.ready (regGuardOf cur hw nr) x cf enc valid rd
    rw [gprVec_of_atState hSt, show (projRegs s).sp = sp from hSt.2.2.1] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSubExtendSp {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Sub.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Sub.form)
    (enc : AddSubExtend.Sub.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Sub.operands x) = false)
    (rd : ¬ x.Rd.toNat < 31) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g (extendedValue true (AddSubExtend.Sub.operands x) g sp).1 fl V) :=
  Timed.forget (stepSubExtendSpTimed good det x mem nextMem hw nr hnext cf enc valid rd)

theorem stepSubsExtendTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Subs.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Subs.form)
    (enc : AddSubExtend.Subs.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Subs.operands x) = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (extendedValue true (AddSubExtend.Subs.operands x) g sp).1)
        sp (some (extendedValue true (AddSubExtend.Subs.operands x) g sp).2) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := subsExtend cur.ready (regGuardOf cur hw nr) x cf enc valid
    rw [gprVec_of_atState hSt, show (projRegs s).sp = sp from hSt.2.2.1] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSubsExtend {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Subs.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Subs.form)
    (enc : AddSubExtend.Subs.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Subs.operands x) = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (extendedValue true (AddSubExtend.Subs.operands x) g sp).1)
        sp (some (extendedValue true (AddSubExtend.Subs.operands x) g sp).2) V) :=
  Timed.forget (stepSubsExtendTimed good det x mem nextMem hw nr hnext cf enc valid)

theorem stepAddsExtendTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Adds.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Adds.form)
    (enc : AddSubExtend.Adds.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Adds.operands x) = false) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (extendedValue false (AddSubExtend.Adds.operands x) g sp).1)
        sp (some (extendedValue false (AddSubExtend.Adds.operands x) g sp).2) V) :=
  contractOfRegFlagsTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := addsExtend cur.ready (regGuardOf cur hw nr) x cf enc valid
    rw [gprVec_of_atState hSt, show (projRegs s).sp = sp from hSt.2.2.1] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAddsExtend {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddSubExtend.Adds.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddSubExtend.Adds.form)
    (enc : AddSubExtend.Adds.data.encode x = w)
    (valid : AddSubExtend.bad (AddSubExtend.Adds.operands x) = false) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (extendedValue false (AddSubExtend.Adds.operands x) g sp).1)
        sp (some (extendedValue false (AddSubExtend.Adds.operands x) g sp).2) V) :=
  Timed.forget (stepAddsExtendTimed good det x mem nextMem hw nr hnext cf enc valid)

theorem stepUmaddlTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Umaddl.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Umaddl.form)
    (enc : Multiply.Umaddl.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Umaddl.op x) (Multiply.Umaddl.operands x) g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := umaddl cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepUmaddl {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Umaddl.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Umaddl.form)
    (enc : Multiply.Umaddl.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Umaddl.op x) (Multiply.Umaddl.operands x) g)) sp fl V) :=
  Timed.forget (stepUmaddlTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepSmaddlTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Smaddl.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Smaddl.form)
    (enc : Multiply.Smaddl.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Smaddl.op x) (Multiply.Smaddl.operands x) g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := smaddl cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSmaddl {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Smaddl.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Smaddl.form)
    (enc : Multiply.Smaddl.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Smaddl.op x) (Multiply.Smaddl.operands x) g)) sp fl V) :=
  Timed.forget (stepSmaddlTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepMsubTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Msub.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Msub.form)
    (enc : Multiply.Msub.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Msub.op x) (Multiply.Msub.operands x) g)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := msub cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepMsub {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Multiply.Msub.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Multiply.Msub.form)
    (enc : Multiply.Msub.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat
        (mulVal (Multiply.Msub.op x) (Multiply.Msub.operands x) g)) sp fl V) :=
  Timed.forget (stepMsubTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepAdrTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddressRelative.Adr.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddressRelative.Adr.form)
    (enc : AddressRelative.Adr.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (AddressRelative.Adr.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.addrRelU false (AddressRelative.Adr.operands x) (snapRegs pc g sp 0#4))) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s atPC cur _ => by
    obtain ⟨t, hc, hel, rp⟩ := adr cur.ready (regGuardOf cur hw nr) x cf enc
    rw [addrRelU_of_atState (g := g) (sp := sp) cur.ready.el atPC] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepAdr {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : AddressRelative.Adr.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some AddressRelative.Adr.form)
    (enc : AddressRelative.Adr.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds (AddressRelative.Adr.operands x).Rd.toNat
        (IsaWitness.Release.Export.KitL1.addrRelU false (AddressRelative.Adr.operands x) (snapRegs pc g sp 0#4))) sp fl V) :=
  Timed.forget (stepAdrTimed good det x mem nextMem hw nr hnext cf enc)

end CertiFFI.Card.Walk.OpStep
end
