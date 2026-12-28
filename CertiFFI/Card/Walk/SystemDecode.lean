/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Unfaulted
public import CertiFFI.Card.Walk.EnvelopeSys
public import CertiFFI.Card.Interrupt.SysSite
public import IsaWitness.Release.Export.TwoRunInterruptDecoderReady

/-! Successful system decodes at a reached decoder input. In particular, the
selected MSR immediate encodings do not take the generic SEE-raising arm. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open IsaWitness.Forms.System.Missing11 IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Interrupt
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.missingSysValid

inductive SysOp where
  | sb
  | readDit (rt : BitVec 5)
  | writeDit (rt : BitVec 5)
  | setDit (crm : BitVec 4)
  | setSsbs (crm : BitVec 4)

namespace SysOp

def word : SysOp → BitVec 32
  | .sb => System.Sb.encode ()
  | .readDit rt => Mrs.encode ⟨1,3,4,2,5,rt⟩
  | .writeDit rt => Msr.encode ⟨1,3,4,2,5,rt⟩
  | .setDit crm => MsrImmediate.rawEncode ⟨3,crm,2⟩
  | .setSsbs crm => MsrImmediate.rawEncode ⟨3,crm,1⟩

def update (op : SysOp) (r : Regs) : Regs :=
  match op with
  | .sb => Register.SEE.set System.Sb.form.seeIndex r
  | .readDit rt => AddSubShift.writeX64 rt (0#39 +++ r.PSTATE.DIT +++ 0#24)
      (Register.SEE.set Mrs.form.seeIndex r)
  | .writeDit rt => { Register.SEE.set Msr.form.seeIndex r with PSTATE :=
      { r.PSTATE with DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access (AddSubShift.rd64 rt r) 24]) } }
  | .setDit crm => { Register.SEE.set MsrImmediate.form.seeIndex r with
      PSTATE := { r.PSTATE with DIT := BitVec.access crm 0 } }
  | .setSsbs crm => { Register.SEE.set MsrImmediate.form.seeIndex r with
      PSTATE := { r.PSTATE with SSBS := BitVec.access crm 0 } }

structure Enabled (s : State) : Prop where
  pass : Unfaulted s.regs
  user : Debug.UserCtx s
  tme : featureAt s.regs .FEAT_TME = false
  sb : featureAt s.regs .FEAT_SB = true
  dit : featureAt s.regs .FEAT_DIT = true
  ssbs : featureAt s.regs .FEAT_SSBS = true
  ready : ∀ f : IsaWitness.Std.Form, f.seeFloor = none → 0 < f.seeIndex → UserReady f s

private theorem select {s : State} (h : Enabled s) {f : IsaWitness.Std.Form}
    (d : FormData f) (data : IsaWitness.Forms.Export.Inventory.fullData f = some d)
    (law : d.lawful = false) (floor : f.seeFloor = none) (pos : 0 < f.seeIndex)
    (x : d.Fields) :
    ∃ c ∈ d.cases, (__DecodeA64 (real := Rat) s.regs._PC.toNat (d.encode x) : SailM Unit) s =
      (c.prog Rat x).run s := by
  have v := (IsaWitness.Forms.Export.Inventory.fullInstance IsaWitness.Release.Export.SveV1Closed.I0 IsaWitness.Release.Export.SveV1Closed.hI0).valid f d data
  have r := h.ready f floor pos
  obtain ⟨c,hc,ctx⟩ := v.covers s r
  have step := v.step
  simp only [FormData.Step, law, Bool.false_eq_true, ↓reduceIte] at step
  exact ⟨c,hc,step c hc Rat x _ s r ctx⟩

theorem decode {s : State} (op : SysOp) (h : Enabled s) :
    ∃ t, (__DecodeA64 (real := Rat) s.regs._PC.toNat op.word : SailM Unit) s = .ok () t ∧
      t.mem = s.mem ∧ t.regs = op.update s.regs := by
  have bt (i : Int) : btiFault {s with regs := Register.SEE.set i s.regs} = false :=
    h.pass.see i _ rfl
  cases op with
  | sb =>
    obtain ⟨c,hc,e⟩ := select h System.Sb.data rfl rfl (by decide +kernel) (by decide +kernel) ()
    change ∃ t, (__DecodeA64 (real := Rat) s.regs._PC.toNat (System.Sb.data.encode ()) : SailM Unit) s = .ok () t ∧ _ at ⊢
    rw [e]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_,KitEnvelopeSys.sb_run false s (bt _) h.sb,rfl,rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_,KitEnvelopeSys.sb_run true s (bt _) h.sb,rfl,rfl⟩
    cases hc
  | readDit rt =>
    obtain ⟨c,hc,e⟩ := select h Mrs.data rfl rfl (by decide +kernel) (by decide +kernel) ⟨1,3,4,2,5,rt⟩
    change ∃ t, (__DecodeA64 (real := Rat) s.regs._PC.toNat (Mrs.data.encode ⟨1,3,4,2,5,rt⟩) : SailM Unit) s = .ok () t ∧ _ at ⊢
    rw [e]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_,KitEnvelopeSys.mrs_dit_run rt false s (bt _) h.tme h.user.el0,(Step.skipState_regs _ _).2,rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_,KitEnvelopeSys.mrs_dit_run rt true s (bt _) h.tme h.user.el0,(Step.skipState_regs _ _).2,rfl⟩
    cases hc
  | writeDit rt =>
    obtain ⟨c,hc,e⟩ := select h Msr.data rfl rfl (by decide +kernel) (by decide +kernel) ⟨1,3,4,2,5,rt⟩
    change ∃ t, (__DecodeA64 (real := Rat) s.regs._PC.toNat (Msr.data.encode ⟨1,3,4,2,5,rt⟩) : SailM Unit) s = .ok () t ∧ _ at ⊢
    rw [e]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_,KitEnvelopeSys.msr_dit_run rt false s (bt _) h.tme h.user,(Step.skipState_regs _ _).2,rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_,KitEnvelopeSys.msr_dit_run rt true s (bt _) h.tme h.user,(Step.skipState_regs _ _).2,rfl⟩
    cases hc
  | setDit crm =>
    have ok : ∀ a : BitVec 4, MsrImmediate.rawEncode ⟨3,a,2⟩ ≠ 0xD500405F#32 ∧
        MsrImmediate.rawEncode ⟨3,a,2⟩ ≠ 0xD500401F#32 := by decide
    let y : MsrImmediate.Fields := ⟨⟨3,crm,2⟩,ok crm⟩
    obtain ⟨c,hc,e⟩ := select h MsrImmediate.data rfl rfl (by decide +kernel) (by decide +kernel) y
    change ∃ t, (__DecodeA64 (real := Rat) s.regs._PC.toNat (MsrImmediate.data.encode y) : SailM Unit) s = .ok () t ∧ _ at ⊢
    rw [e]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_,KitEnvelopeSys.msr_imm_dit_run crm (ok crm) false s (bt _) h.tme h.dit,rfl,rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_,KitEnvelopeSys.msr_imm_dit_run crm (ok crm) true s (bt _) h.tme h.dit,rfl,rfl⟩
    cases hc
  | setSsbs crm =>
    have ok : ∀ a : BitVec 4, MsrImmediate.rawEncode ⟨3,a,1⟩ ≠ 0xD500405F#32 ∧
        MsrImmediate.rawEncode ⟨3,a,1⟩ ≠ 0xD500401F#32 := by decide
    let y : MsrImmediate.Fields := ⟨⟨3,crm,1⟩,ok crm⟩
    obtain ⟨c,hc,e⟩ := select h MsrImmediate.data rfl rfl (by decide +kernel) (by decide +kernel) y
    change ∃ t, (__DecodeA64 (real := Rat) s.regs._PC.toNat (MsrImmediate.data.encode y) : SailM Unit) s = .ok () t ∧ _ at ⊢
    rw [e]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_,KitEnvelopeSys.msr_imm_ssbs_run crm (ok crm) false s (bt _) h.tme h.ssbs,rfl,rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_,KitEnvelopeSys.msr_imm_ssbs_run crm (ok crm) true s (bt _) h.tme h.ssbs,rfl,rfl⟩
    cases hc

end SysOp
end CertiFFI.Card.Walk
end
