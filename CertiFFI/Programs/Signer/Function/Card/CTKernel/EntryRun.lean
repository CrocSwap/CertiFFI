/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryAccess
public import CertiFFI.Card.Interrupt.OriginTop
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Visits

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Interrupt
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
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool}
  {r : LaunchRecord} {k : LinuxK} {s : State} {E : Env}

variable {t : State} {n N : Nat}

private theorem pathEL {main : Nat} {l : LinuxK} {xs ks os}
    (p : PathOf (user main) k s xs ks os l t) (hs : s.regs.PSTATE.EL = 0#2) :
    t.regs.PSTATE.EL = 0#2 := by
  induction p with
  | nil => exact hs
  | cons _ e _ ih => exact ih e.2.2.2.2.2.2.2

include r k in
theorem runEL (run : Run E n s t) (hs : s.regs.PSTATE.EL = 0#2) :
    t.regs.PSTATE.EL = 0#2 := by
  obtain ⟨_,_,_,p,_⟩ := run.path r.main k
  exact pathEL (main := r.main) p hs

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

theorem runProgress {post : State → Prop} (w : E.writes = ctWriteScope a) (ret : E.ret = a.ret)
    (run : Run E n s t) (bound : n ≤ N) (done : CardReturned a.ret t) (out : post t) :
    progress r.main N a.ret (fun _ => ctWriteScope a) post k s := by
  obtain ⟨xs,ks,os,p,len,within,writes⟩ := run.bounded r.main k
  rw [w] at writes
  exact ⟨xs,ks,os,t,p,by rw [len]; exact bound,done,
    fun st h returned => (within st h).1 (returned.2.trans ret.symm),out,writes⟩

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

theorem CtSignX.result {pc : VA} {es : EcdsaSpec}
    {nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a)} {ctx : Bytes 200}
    (x : CtSignX L a img F sk msg nd r k s) (core : OnCore s)
    (acc : EntryY.AccessOK (ctFullScope L a) k s) (atPC : At E pc s)
    (w : E.writes = ctWriteScope a) (ret : E.ret = a.ret)
    (run : Run E n s t) (bound : n ≤ N) (pcRet : t.regs._PC = a.ret)
    (post : CtSignPost r L a es nc ctx sk msg nd k s k t)
    (forms : EntryForms r L a E k s) :
    CtSignResult N r L a es nc ctx sk msg nd k s := by
  have done : CardReturned a.ret t := ⟨runEL (r := r) (k := k) run x.env.level, pcRet⟩
  have pureRun := runProgress (r := r) (k := k)
    (post := CtSignPost r L a es nc ctx sk msg nd k s k) w ret run bound done post
  refine ⟨pureRun, ?_⟩
  intro M D C phy
  apply ctSignReturns_of_realTransfer (phy.bind core) pureRun (x.initial core acc atPC)
  apply coverageOfVisits pureRun _ done
  obtain ⟨_,_,_,path,_,each⟩ := run.path r.main k
  exact Visits.ofPath path fun p hp step => supplyOfForm (forms _ _ _ _ path each p hp step)

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
