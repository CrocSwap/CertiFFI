/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem

/-! Use a generated prefix as lookahead from an arbitrary reached state. -/
open IsaWitness.Release.Export.SvebM1b (pair16)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.Region OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.UserView CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- Every reached state supplies its own snapshot. Drop the prefix's data
postcondition while retaining the exact duration and destination. -/
theorem Timed.ofSnapshots {n : Nat} {E : Env} {pc dst : BitVec 64}
    (step : ∀ (s₀ : State) g sp V, ∃ Q, Timed n E pc dst (atState s₀ g sp none V) Q) :
    Timed n E pc dst (fun _ => True) (fun _ => True) := by
  intro s start _
  obtain ⟨_,edge⟩ := step s s.regs.gpr s.regs.SP_EL0 (el0ReadByte? (seeReset s))
  obtain ⟨t,one,run,exit,_⟩ := edge s start ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
  exact ⟨t,one,run,exit,trivial⟩

open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms

/-- Look ahead through just the caller's ADD immediate. The destination
is a GPR and the source may be SP. Later block accesses are irrelevant. -/
theorem Timed.addGpr {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (dst : x.Rd.toNat < 31) (cf : classifyForm w = some AddSubImm.Add.form)
    (enc : AddSubImm.Add.data.encode x = w) :
    Timed 1 E pc nextPC (fun _ => True) (fun _ => True) := by
  apply Timed.ofSnapshots
  intro s g sp V
  exact ⟨_, stepAddGprTimed good det x mem nextMem hw nr hnext dst cf enc⟩

/-- Look ahead through just the caller's SUB immediate. The destination
is a GPR and the source may be SP. Later block accesses are irrelevant. -/
theorem Timed.subGpr {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} (x : AddSubImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (dst : x.Rd.toNat < 31) (cf : classifyForm w = some AddSubImm.Sub.form)
    (enc : AddSubImm.Sub.data.encode x = w) :
    Timed 1 E pc nextPC (fun _ => True) (fun _ => True) := by
  apply Timed.ofSnapshots
  intro s g sp V
  exact ⟨_, stepSubGprTimed good det x mem nextMem hw nr hnext dst cf enc⟩

open IsaWitness.Forms.Impl.Forms.LoadStore SvebM1b KitMem

/-- The pair must be available at the actual address after the child returns. -/
def PairReady (x : LdpOffset.Fields) (s : State) : Prop :=
  stackOK s.regs.SP_EL0 x.Rn ∧ ∃ lo hi, ReadOK s (el0ReadByte? (seeReset s))
    (baseOf s.regs.gpr s.regs.SP_EL0 x.Rn + LdpOffset.offset x) 16 (pair16 lo hi)

theorem Timed.ldpX {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} (x : LdpOffset.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdpOffset.form) (enc : LdpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false)
    (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31) :
    Timed 1 E pc nextPC (PairReady x) (fun _ => True) := by
  rintro s start ⟨sp,lo,hi,read⟩
  have edge := stepLdpXTimed (g := s.regs.gpr) (sp := s.regs.SP_EL0) (fl := none)
    good det x mem nextMem hw nr hnext cf enc sf ov rt rt2 rfl sp read
  obtain ⟨t,one,path,exit,_⟩ := edge s start ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
  exact ⟨t,one,path,exit,trivial⟩

/-- A resumed unsigned load consumes the bytes and alignment of its own
reached address. The snapshot may contain arbitrary data in other registers. -/
def ScalarReady (x : LdrImmU.Fields) (s : State) : Prop :=
  let b := baseOf s.regs.gpr s.regs.SP_EL0 x.Rn + LdrImmU.offset x
  let n := IsaWitness.Forms.Impl.LdstKit.dbytes (LdrImmU.dsz x)
  stackOK s.regs.SP_EL0 x.Rn ∧ ∃ d, ReadOK s (el0ReadByte? (seeReset s)) b n d ∧
    IsaWitness.Std.Mem.Store.isAligned b n = true

theorem Timed.ldrU {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} (x : LdrImmU.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmU.form) (enc : LdrImmU.encode x = w)
    (rt : x.Rt.toNat ≠ 31) (sz : Table.Width (IsaWitness.Forms.Impl.LdstKit.dbytes (LdrImmU.dsz x))) :
    Timed 1 E pc nextPC (ScalarReady x) (fun _ => True) := by
  rintro s start ⟨sp,d,read,al⟩
  have edge := stepLdrUTimed (g := s.regs.gpr) (sp := s.regs.SP_EL0) (fl := none)
    good det x d mem nextMem hw nr hnext cf enc rt rfl sp sz read al
  obtain ⟨t,one,path,exit,_⟩ := edge s start ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
  exact ⟨t,one,path,exit,trivial⟩

end CertiFFI.Card.Walk.OpStep
end
