/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.FetchBytes
public import IsaWitness.ModelIface.Step.Export.S3Prefix
public import CertiFFI.Card.Interrupt.Cycle
public import CertiFFI.Card.Rules.Release.Export.SeeResetView
public import IsaWitness.Release.Export.TwoRunFetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.SeeProjectionCore

/-! Exception entry before instruction execution leaves the retry registers
and logical bytes intact. No requirement on the next kernel transition. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate hiding userRegs
open IsaWitness.Release.Export.FaultProjection
open IsaWitness.Release.Export.TwoRunMachineTop
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

variable {P : VA → Prop} {Config : LinuxK → State → Prop}
  {k l : LinuxK} {p : RunStep} {s t : State}

theorem regsOfSaved (el : s.regs.PSTATE.EL = 0#2) (h : SavedAt s t) :
    userRegs s = userRegs t := by
  obtain ⟨away,regs,dit,ssbs,bt,il⟩ := h
  simp only [userRegs,el,beq_self_eq_true,beq_eq_false_iff_ne.mpr away,
    Bool.false_eq_true,↓reduceIte,regs,dit,ssbs,bt,il]

theorem regsOfReset (s : State) : userRegs (resetSeeV42 s) = userRegs s := by
  have h : IsaWitness.Std.UserView.projRegs (resetSeeV42 s) =
      IsaWitness.Std.UserView.projRegs s :=
    IsaWitness.Cycle.Proof.User.Entry.resetSeeState_projRegs s
  unfold userRegs
  rw [h]
  rfl

theorem earlyRetry (start : Start P k p l s) (el : s.regs.PSTATE.EL = 0#2)
    (saved : SavedAt (resetSeeV42 s) t) (cfg : ∀ v, cfgAt t v = cfgAt (resetSeeV42 s) v)
    (mem : t.mem = (resetSeeV42 s).mem) : Outcome P Config k p l s t := by
  apply Outcome.of_retry saved.1
  refine ⟨start.regs.trans ((regsOfReset s).symm.trans (regsOfSaved el saved)),?_,?_⟩
  · intro v _
    left
    apply content_of_raw
    change el0ReadByte? t v = el0ReadByte? s v
    rw [← SeeResetView.el0ReadByte?_seeReset s]
    change el0ReadByte? t v = el0ReadByte? (resetSeeV42 s) v
    have maps : memOf t = memOf (resetSeeV42 s) := by unfold memOf; rw [mem]
    simp only [el0ReadByte?,cfg,maps,mem]
  · intro v changed
    have h := changed.2
    rw [ite_eq_right saved.1] at h
    obtain ⟨a,_,ne⟩ := h
    exact (ne (congrArg (fun m => m.get? a) mem.symm)).elim

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.UserView (StepReady CycleInterruptEntryConfig)
open IsaWitness.Std.SveV1 IsaWitness.Export.S3InterruptRoute IsaWitness.Cycle.Proof.User

structure InterruptReady (s : State) : Prop where
  save : SaveProfile s
  ready : StepReady s
  config : CycleInterruptEntryConfig s.regs
  host : runVal (TranslationRegime EL0) s = some .Regime_EL20
  tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1
  irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1

def FetchReadyAt (s : State) : Prop :=
  ∃ c acc, FetchHyp s c acc ∧ c.regime = .Regime_EL20

theorem handlesPending (ready : ∀ l s, Config l s → s.regs.PSTATE.EL = 0#2 →
    InterruptReady (resetSeeV42 s)) : Handles P Config k p AsyncInterruptOutcome := by
  intro l s t h _ start _ el pending
  have r := ready l s h el
  obtain ⟨a,b,c⟩ := async_projection r.save r.ready r.config r.host r.tge r.irq pending
  exact earlyRetry start el a b c

theorem Start.pc (start : Start P k p l s) (el : s.regs.PSTATE.EL = 0#2)
    (ref : p.pre.regs.PSTATE.EL = 0#2) : s.regs._PC = p.pre.regs._PC := by
  have h := congrArg (fun x : OSWitness.Machine.UserRegs => x.pc) start.regs.symm
  simpa only [OSWitness.Machine.userRegs,UserView.projRegs,el,ref,beq_self_eq_true,
    ↓reduceIte] using h

theorem handlesFetch (ref : p.pre.regs.PSTATE.EL = 0#2)
    (aligned : p.pre.regs._PC.toNat % 4 = 0)
    (ready : ∀ l s, Config l s → s.regs.PSTATE.EL = 0#2 →
      SaveProfile (resetSeeV42 s) ∧ FetchReadyAt (resetSeeV42 s)) :
    Handles P Config k p FetchStageFault := by
  intro l s t h _ start _ el fault
  obtain ⟨save,c,acc,hyp,host⟩ := ready l s h el
  have al : (resetSeeV42 s).regs._PC.toNat % 4 = 0 := by
    change s.regs._PC.toNat % 4 = 0
    rw [start.pc el ref]; exact aligned
  obtain ⟨a,b,d⟩ := fetchFault_projection save hyp al host fault
  exact earlyRetry start el a b d

open IsaWitness.Std.UserView (cycleDraws fetchWord? el0FetchByte? userPrefix userFetchAddr userMid)
open IsaWitness.ModelIface
open IsaWitness.Std.Exception
set_option maxHeartbeats 800000

theorem resetWord (s : State) (v : VA) :
    fetchWord? (resetSeeV42 s) v = fetchWord? s v := by
  simp only [resetSeeV42,fetchWord?,el0FetchByte?,Leak.AtEL.Irq.cfgAt_seeReset]
  rfl

theorem Reference.reach {w : BitVec 32} (ref : Reference P p w)
    (start : Start P k p l s) (el : s.regs.PSTATE.EL = 0#2)
    (a : Access P l s) (clean : CodeClean p) (sep : FetchSeparated s)
    (ready : FetchReadyAt (resetSeeV42 s))
    {req : InterruptReq} {s0 s1 s2 s3 s4 f m : State}
    {d fetched : __InstrEnc × BitVec 32} {pc : BitVec 64}
    (draw : cycleDraws (resetSeeV42 s) = .ok req s0)
    (poll : TakePendingInterrupts req s0 = .ok false s1)
    (reset : resetCheck s1 = .ok () s2) (pre : userPrefix s2 = .ok d s3)
    (addr : userFetchAddr s3 = .ok pc s4)
    (fetch : __FetchInstr pc s4 = .ok fetched f)
    (mid : userMid fetched.1 fetched.2 f = .ok () m) :
    ReachExec (resetSeeV42 s) f m d w := by
  obtain ⟨c,acc,hyp,_⟩ := ready
  obtain ⟨_,_,_,_,r,u,b⟩ := Step.S3Prefix.Facts.partPrefix_step
    (resetSeeV42 s) hyp.exec.1 req s0 s1 draw poll
  rw [reset] at r; cases r
  rw [pre] at u; cases u
  rw [addr] at b; cases b
  have reach : ReachFetch (resetSeeV42 s) s4 d :=
    ⟨req,s0,s1,s2,s3,draw,poll,reset,pre,addr⟩
  have eq : (resetSeeV42 s).regs._PC = p.pre.regs._PC := start.pc el ref.el
  have al : (resetSeeV42 s).regs._PC.toNat % 4 = 0 := eq.symm ▸ ref.aligned
  obtain ⟨enc,got⟩ := word_of_fetch hyp al reach fetch
  rw [resetWord,eq] at got
  have word := ref.fetchWord a start sep clean got
  have e : fetched = (.__A64,w) := Prod.ext enc word
  subst fetched
  exact ⟨s4,reach,fetch,mid⟩

end CertiFFI.Card.Interrupt
end
