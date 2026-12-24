/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.ReplayBound
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryAccess
public import CertiFFI.Card.Interrupt.OriginTop
public import CertiFFI.Card.Interrupt.Entry.Visits
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.Launch

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk.FirstReturn
open CertiFFI.Card.Walk hiding Bytes
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open KitMem
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Deploy OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool}
  {r : LaunchRecord} {k : LinuxK} {s : State} {E : Env}

variable {t : State} {n : Nat}

private theorem pathEL {main : Nat} {l : LinuxK} {xs ks os}
    (p : PathOf (user main) k s xs ks os l t) (hs : s.regs.PSTATE.EL = 0#2) :
    t.regs.PSTATE.EL = 0#2 := by
  induction p with
  | nil => exact hs
  | cons _ e _ ih => exact ih e.2.2.2.2.2.2.2

theorem runFrame (dis : CtSignDisjoint L a) (w : E.writes = ctWriteScope a)
    (run : Run E n s t) : (ctSignFrame r L a).rel (k,s) (k,t) := by
  intro v hv away
  have eq : userMem t v = userMem s v := run.frame v (dis.fullScope_low hv) (by rwa [w])
  change (userMem s v <|> r.os.space.stored k v) = (userMem t v <|> r.os.space.stored k v)
  rw [eq]

theorem runABI (hs : s.regs.PSTATE.EL = 0#2) (ht : t.regs.PSTATE.EL = 0#2)
    (run : Run E n s t) (sp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (regs : ∀ i : Fin 31, 19 ≤ i.val → t.regs.gpr[i] = s.regs.gpr[i]) :
    CertiFFI.Card.PreservedV1 (userSide s) (userSide t) := by
  obtain ⟨fp,dit,ssbs,tls,ro⟩ := run.extra
  refine ⟨fun i hi _ => regs i hi, sp, fp, ?_, ?_, tls, ro⟩
  · change (if (t.regs.PSTATE.EL == 0#2) = true then t.regs.PSTATE.DIT else _) =
      (if (s.regs.PSTATE.EL == 0#2) = true then s.regs.PSTATE.DIT else _)
    rw [ht,hs]
    exact dit
  · change (if (t.regs.PSTATE.EL == 0#2) = true then t.regs.PSTATE.SSBS else _) =
      (if (s.regs.PSTATE.EL == 0#2) = true then s.regs.PSTATE.SSBS else _)
    rw [ht,hs]
    exact ssbs

variable {D : DeploymentConstraints r.os} {M : RealSys} {C : ChipMemConfig}

theorem CtSignPhysical.observations (h : CtSignPhysical r L a D M C s) :
    AdequateObs r.vvar r.vdso r.fa Rat D r.tidOf M := by
  intro k st o src l step
  cases o with
  | none =>
    have y := h.y _ _ _ _ step
    refine ⟨⟨fun e => (Bool.false_ne_true e).elim,fun e => ?_⟩,y.source⟩
    subst src
    exact False.elim y.interrupt
  | some c =>
    obtain ⟨_,kind,_,_,pre,post,eq⟩ := h.shape _ _ _ _ _ step
    rw [h.labels _ _ _ _ _ step]
    exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,kind,eq,pre,post⟩

theorem CtSignPhysical.bind (h : CtSignPhysical r L a D M C s) (core : OnCore s) :
    Inputs r D M C (ctFullScope L a) (entryConfig r (ctFullScope L a) (MachineProfile s)) := by
  apply inputsOfY h.shape h.isa (fun _ _ _ _ step => (h.y _ _ _ _ step).action)
    h.observations h.c2 h.single (fun _ p => p.replay.2.2.1)
  · intro c isa controls tables fetch
    obtain ⟨_,chip⟩ := core
    obtain ⟨_,hw,_⟩ := isa
    have ctl := controls.2.origins chip controls.1
    obtain ⟨data,walk⟩ := machineTopOrigins hw ctl tables fetch
    exact ⟨data,walk⟩
  · rw [scope_idem]
    exact h.y

variable {sk msg : Bytes 32} {nd : Option (Bytes 32)}

/-- The shared cursor's first instruction already certifies the S3 backing
used by the replay profile. The remaining controls come from the entry. -/
theorem CtSignX.initial {pc : VA} (x : CtSignX L a img F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope L a) k s) (atPC : At E pc s) :
    entryConfig r (ctFullScope L a) (MachineProfile s) k s := by
  obtain ⟨i,chip⟩ := core
  obtain ⟨_,_,_,cursor⟩ := atPC
  obtain ⟨_,_,_,start⟩ := cursor.ready.start
  have bti : featureAt s.regs .FEAT_BTI = true := by
    have on : ∀ j : Fin 20, (IsaWitness.Chip.GB10.core j).implemented .FEAT_BTI = some true :=
      by decide +kernel
    exact chip.2.2 _ _ (on i)
  have sys := x.system
  have os := sys.os
  have controls := MachineProfile.ofEntry (s := s) sys.chip
    ⟨os.software,os.debugOff,os.catchQuiet,os.cycleReady,os.syncCfg,os.memCfg,os.pmuUserOff,
      os.noStep,start.H.hdataBacked⟩ sys.run sys.host.1 sys.host.2.1 sys.host.2.2
      sys.feat.1 sys.feat.2 bti sys.btypeNext
  unfold entryConfig EntryY.Config
  rw [ite_eq_left x.env.level,scope_idem]
  exact ⟨controls,acc⟩

/-- Local replay obligations over the instructions actually visited. -/
def EntryForms (r : LaunchRecord) (L : CtKernelLayout) (a : CtSignArgs)
    (E : Env) (k : LinuxK) (s : State) : Prop :=
  ∀ xs ks os t, PathOf (cycleEdge r.main) k s xs ks os k t →
    (∀ p ∈ xs, Within E p) → ∀ p ∈ xs, cycleEdge r.main k p .user k →
    Form (ctFullScope L a) (entryConfig r (ctFullScope L a) (MachineProfile s)) k p

/-- Only visits on an actual returning walk must be certified. -/
def ReturnForms (r : LaunchRecord) (L : CtKernelLayout) (a : CtSignArgs)
    (E : Env) (k : LinuxK) (s : State) : Prop :=
  ∀ n t, Run E n s t → t.regs._PC = E.ret →
    ∀ xs ks os, PathOf (cycleEdge r.main) k s xs ks os k t → xs.length = n →
      (∀ p ∈ xs, Within E p) → ∀ p ∈ xs, cycleEdge r.main k p .user k →
      Form (ctFullScope L a) (entryConfig r (ctFullScope L a) (MachineProfile s)) k p

theorem EntryForms.returning (h : EntryForms r L a E k s) : ReturnForms r L a E k s :=
  fun _ t _ _ xs ks os path _ => h xs ks os t path

/-- Progress, the finite bound and physical replay use the very same visits. -/
theorem CtSignX.result {pc : VA} {es : EcdsaSpec}
    {nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a)} {ctx : Bytes 200}
    (x : CtSignX L a img F sk msg nd r k s) (core : OnCore s)
    (acc : EntryY.AccessOK (ctFullScope L a) k s) (atPC : At E pc s)
    (w : E.writes = ctWriteScope a) (ret : E.ret = a.ret)
    (run : Run E n s t) (pcRet : t.regs._PC = a.ret)
    (post : t.regs.PSTATE.EL = 0#2 → CtSignPost r L a es nc ctx sk msg nd k s k t)
    (forms : ReturnForms r L a E k s) :
    CtSignResult Replay.limit r L a es nc ctx sk msg nd k s := by
  obtain ⟨xs,ks,os,path,len,each⟩ := run.path r.main k
  have returned := pcRet.trans ret.symm
  have visits := forms n t run returned xs ks os path len each
  have init := x.initial core acc atPC
  have bound := Replay.uniform path returned x.user.el init each visits
  have el := pathEL (main := r.main) path x.env.level
  have done : CardReturned a.ret t := ⟨el,pcRet⟩
  have pureRun : progress r.main Replay.limit a.ret (fun _ => ctWriteScope a)
      (CtSignPost r L a es nc ctx sk msg nd k s k) k s := by
    refine ⟨xs,ks,os,t,path,bound,done,fun st h early =>
      (each st h).1 (early.2.trans ret.symm),post el,?_⟩
    intro left st right split v lo diff
    have mem : st ∈ xs := by rw [split]; simp
    rw [← w]
    exact Classical.byContradiction fun out => diff ((each st mem).2.2.1 v lo out).symm
  refine ⟨pureRun, ?_⟩
  intro M D C phy
  apply ctSignReturns_of_realTransfer (phy.bind core) pureRun init
  apply coverageOfVisits pureRun _ done
  exact Visits.ofPath path fun p hp step => supplyOfForm (visits p hp step)

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
