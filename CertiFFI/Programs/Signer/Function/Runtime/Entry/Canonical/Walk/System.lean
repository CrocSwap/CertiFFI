/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.ToAlloc
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Defs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open S3RebuildCfg CycleKeepsUser CycleKeepsUserSplitPL CycleKeepsUserSplitPT
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof IsaWitness.Release
open ArmFull ArmFull.Functions

variable {s t : State} {base pa : VA}

theorem featureEq (ag : Agree rebuildLocs (seeReset s).regs (seeReset t).regs) (f : Feature) :
    featureAt t.regs f = featureAt s.regs f := by
  have a : Agree rLocs (seeReset s).regs (seeReset t).regs :=
    fun l hl => ag l (rLocs_sub l hl)
  have eq := featureAt_of_agree a (by decide)
  exact (eq f).symm

theorem hostEq (sys : EntryS base pa s)
    (ag : Agree rebuildLocs (seeReset s).regs (seeReset t).regs) :
    HostCfg (seeReset t) := by
  obtain ⟨_,_,_,scope,_⟩ := sys.cfg0
  obtain ⟨regime,hcr,scr⟩ := CardJoinKit.host_of_rebuildAgree (s' := seeReset t) scope.cfg ag
  have hh : Register.HCR_EL2.get (seeReset t).regs = Register.HCR_EL2.get (seeReset s).regs := hcr
  have hs : Register.SCR_EL3.get (seeReset t).regs = Register.SCR_EL3.get (seeReset s).regs := scr
  unfold HostCfg
  rw [regime,hh,hs]
  exact sys.host

theorem systemAtCall {code : Text} {p : VA} {v : BitVec 32}
    (sys : EntryS base pa s) (quiet : Quiet s)
    (ag : Agree rebuildLocs (seeReset s).regs (seeReset t).regs)
    (cur : Cursor code t p v) (enc : t.regs.«__ThisInstrEnc» = .__A64) :
    Callees.SysEntry t := by
  obtain ⟨c,a,_,start⟩ := cur.ready.start
  have h := platform_of_start start
  have scope : InScope (seeReset t) (seeReset t).regs._PC a c := by
    cases start.H.tr <;> assumption
  have fe := featureEq (s := s) (t := t) ag
  refine ⟨hostEq sys ag,h.chip,h.os,h.run,h.scope,h.emu,h.user,
    ⟨c,a,start.H.hacc,scope,cur.small c scope.cfg⟩,cur.ready.next,cur.bt,
    ?_,?_,?_,?_,by rw [enc]; intro h; cases h⟩
  · rw [fe,fe]
    exact sys.feat
  · rw [fe,fe,fe]
    exact quiet.absent
  · exact (fe .FEAT_LS64).trans quiet.ls64
  · have eq := scope.cfg
    change Register.__tlb_enabled.get (seeReset t).regs = false
    cases e : Register.__tlb_enabled.get (seeReset t).regs
    · rfl
    · have e' : (seeReset t).regs.bank_Bool Bank_Bool.__tlb_enabled = true := e
      unfold cfgAt at eq
      simp [e', Translate.need] at eq

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
