/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.Internal.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.EventsPrefix
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.ModelIface.Step.Export.SveV1.M
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload

open IsaWitness.Release.Export.Assumptions (RunPremises)
public section
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.Assumptions.RunPremises
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Std.Translate IsaWitness.Std.Leak IsaWitness.Std.Leak.FetchND.V3
namespace CertiFFI.Card.Rules.Release.Export.Fetch68
set_option autoImplicit false

variable [fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
variable {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}

/-- Recover the mapped word and the RAM property at the actual fetch cut. -/
theorem mapped (ready : UserReadyCycle s) (run : RunPremises s c acc)
    (ss : s.regs.PSTATE.SS = 0#1) (out : FetchOutcome s s.regs._PC c acc)
    (hit : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64,w) t) :
    FetchScope s ∧ cfgAt s s.regs._PC = some c ∧ fetchWord? s s.regs._PC = some w ∧
    ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ isMMIO pa = false := by
  cases out with
  | exc _ _ bad _ _ => rw [hit] at bad; contradiction
  | ok _ _ good al selected _ _ =>
    rw [hit] at good
    cases good
    obtain ⟨alt,mem,pa,a,g,p,ok,_,word,_⟩ := selected
    have align : s.regs._PC.toNat % 4 = 0 := by
      simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat al
    cases run.tr with
    | fault _ _ _ _ fault => rw [fault alt mem] at ok; cases ok
    | mapped scope _ allOk =>
      obtain ⟨_,_,_,_,eq,ram,_,back⟩ := allOk alt mem
      rw [ok] at eq
      cases eq
      refine ⟨⟨⟨run.el0,run.aarch64,run.hnoIllegal,align,ss⟩,
        ready.cfg.debugOff.mdscr.1,acc,c,run.hacc,scope⟩,scope.cfg,?_,?_⟩
      · rw [word]
        refine fa.fetchWord_readWordLE s _ c pa alt.update scope.cfg align ?_ ram back
        rw [← fa.ifetchAcc_access run.hacc]
        obtain ⟨only,one⟩ := List.length_eq_one_iff.mp
          (fa.singleAlt c (memOf s) (accessOf acc true) s.regs._PC run.noResidual)
        rw [one] at mem
        obtain rfl := List.mem_singleton.mp mem
        unfold okResult
        rw [one]
        rcases alt with ⟨o,u⟩
        simp only at ok
        subst o
        rfl
      · rw [← fa.ifetchAcc_access run.hacc]
        intro other member
        obtain ⟨addr,attrs,ng,gp,result,physical,_⟩ := allOk other member
        exact ⟨addr,attrs,ng,gp,result,physical 0 (by decide)⟩

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]

theorem frame (ready : UserReadyCycle s) (run : RunPremises s c acc)
    (ss : s.regs.PSTATE.SS = 0#1) (out : FetchOutcome s s.regs._PC c acc)
    (hit : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64,w) t) :
    t.regs = Register.InGuardedPage.set (Register.InGuardedPage.get t.regs)
      (Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs)) := by
  obtain ⟨scope,_,word,_⟩ := mapped ready run ss out hit
  obtain ⟨_,_,_,_,good,_,_,regs,_⟩ := StepInt.fetchProducer s scope w word
  rw [hit] at good
  cases good
  rw [regs]
  rfl

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

theorem quiet (ready : UserReadyCycle s) (run : RunPremises s c acc)
    (ss : s.regs.PSTATE.SS = 0#1) (out : FetchOutcome s s.regs._PC c acc)
    (hit : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64,w) t)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨scope,cfg,word,ram⟩ := mapped ready run ss out hit
  obtain ⟨δ,app,nil⟩ := fetch_mapped_noData s scope c cfg ram w word host
    ready.cfg.debugOff.mdscr.2 (hde_of_off ready.cfg.debugOff)
  rw [hit] at app
  change t.events.toList = s.events.toList ++ δ at app
  rw [eventDelta_of_append app,nil]

#print axioms frame
#print axioms quiet
end CertiFFI.Card.Rules.Release.Export.Fetch68
