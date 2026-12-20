/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Transfer
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Actual

public import OSWitness.Standard.V1TraceShape
public import OSWitness.Standard.V1DeriveSail
public import CertiFFI.Card.Interrupt.FetchOffGICDefs

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source Label)
open OSWitness.Standard.SealStep (PathOf)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
set_option autoImplicit false


open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge

/-- Ports for the two architecture coverage facts, over the very trace
identified by the observed step. -/
@[expose] def CycleCoverage (M : RealSys) : Prop :=
  ∀ k st c src l, M.step k st (some c,src) l →
    Thread.CoveredTTW Thread.armCls c.trace.log ∧ (∀ e ∈ c.trace.log, Thread.InRange e)

/-- The physical inputs and local trace obligations. At an encountered
cycle the label, ISA witness and latest reads will determine the Sail step. -/
structure Inputs (r : LaunchRecord) (D : DeploymentConstraints r.os) (M : RealSys)
    (C : ChipMemConfig) (P : VA → Prop) (Config : LinuxK → State → Prop) : Prop where
  shape : AdequateShape r.main M
  isa : AdequateIsa Rat M
  kernel : AdequateKernel r.vvar r.vdso r.fa Rat D r.tidOf r.main M
  source : AdequateObs r.vvar r.vdso r.fa Rat D r.tidOf M
  c2 : RealC2 M C
  single : ∀ k st c src l, M.step k st (some c,src) l → c.trace.singleThreaded
  trace : ∀ k st c src l, M.step k st (some c,src) l → Config k st.pre →
    (st.pre.regs.PSTATE.EL = 0#2 → CertiFFI.Card.Interrupt.FetchNoGIC.FetchOffGIC st.pre) →
    TraceControls st.pre ∧ WalkDisj.ReadDescDisj st.pre ∧ TraceOrigins st.pre c
  restore : ∀ k st src l, M.step k st (none,src) l → Restores P Config k st src l

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {M : RealSys}
  {C : ChipMemConfig} {P : VA → Prop} {Config : LinuxK → State → Prop}
  {k l : LinuxK} {s t : State} {xs : List RunStep} {ks : List LinuxK}
  {ls : List (Option CycleObs × Source)}

theorem Inputs.covered (h : Inputs r D M C P Config) {c : CycleObs}
    {st : RunStep} {src : Source} (action : M.step k st (some c,src) l)
    (valid : Config k st.pre)
    (fetch : st.pre.regs.PSTATE.EL = 0#2 → CertiFFI.Card.Interrupt.FetchNoGIC.FetchOffGIC st.pre) :
    Thread.CoveredTTW Thread.armCls c.trace.log ∧ (∀ e ∈ c.trace.log, Thread.InRange e) := by
  obtain ⟨ctl,tables,origins⟩ := h.trace _ _ _ _ _ action valid fetch
  exact coverageOfStep (machineClassification Rat (EL0.hTop_el0 Rat)) h.shape h.isa action ctl tables origins

/-- Whole-system adequacy requires coverage outside a first-return path as well. -/
theorem Inputs.adequate (h : Inputs r D M C P Config) (full : CycleCoverage M) :
    Adequate r.vvar r.vdso r.fa Rat D r.tidOf r.main M :=
  Seal.Paths.adequateOfSteps (r := r) C h.shape h.isa
    (adequateSail_of_shape_isa_mem Rat r.main M h.shape h.isa fun _ _ _ _ _ step =>
      readsLatest_of_cycle h.c2 step (h.single _ _ _ _ _ step)
        (full _ _ _ _ _ step).1 (full _ _ _ _ _ step).2) h.kernel h.source h.c2 h.single
    (fun a b c d e hit => (full a b c d e hit).1)
    (fun a b c d e hit => (full a b c d e hit).2)

/-- Retain hardware and memory evidence at each raw observed cycle. -/
@[expose] def Observed (xs : List RunStep) (ls : List (Option CycleObs × Source)) : Prop :=
  ∀ (i : Nat) st c src, xs[i]? = some st → ls[i]? = some (some c,src) →
    src = .user ∧ Label st (some c) ∧ PointwiseHwISAC Rat c ∧
    ReadsLatest c ∧ Thread.CoveredTTW Thread.armCls c.trace.log ∧
    (∀ e ∈ c.trace.log, Thread.InRange e)

theorem Inputs.observed (h : Inputs r D M C P Config)
    (path : RealPath M k s xs ks ls l t) (cfg : Configured Config xs ks)
    (ok : FetchesOK xs (ls.map Prod.snd)) : Observed xs ls := by
  intro i st c src pos label
  obtain ⟨a,b,o,source,idx,_,eq,action⟩ := real_step path pos
  cases Option.some.inj (eq.symm.trans label)
  have user : src = .user := (h.source _ _ _ _ _ action).1.mp rfl
  have need := ok i st src pos (by simp [List.getElem?_map,label])
  have cov := h.covered action (cfg i st a pos idx) (need user)
  have latest := readsLatest_of_cycle h.c2 action (h.single _ _ _ _ _ action) cov.1 cov.2
  exact ⟨(h.source _ _ _ _ _ action).1.mp rfl,(h.shape _ _ _ _ _ action).2.2.2.1,
    h.isa _ _ _ _ _ action,latest,cov⟩

/-- Only user cycles and exception entries on the selected path consume
a translation residual check. Each check uses the actual pre-state PC. -/
@[expose] def Fetches (xs : List RunStep) (ls : List (Option CycleObs × Source)) : Prop :=
  ∀ (i : Nat) st label, xs[i]? = some st → ls[i]? = some label → FetchAttempt st label.2

/-- Attribution and complete selection of this path remain explicit. -/
theorem fetchesOfHistory {hist : RunHistory} {input : NoResidual.Inputs}
    (holds : NoResidual.Holds hist input)
    (selected : ∀ (i : Nat) st label, xs[i]? = some st → ls[i]? = some label →
      (label.2 = .user ∨ ∃ t, label.2 = .entry t) →
      ∃ tid pos, hist.atPoint tid pos = some st.pre ∧ input.selected tid pos st.pre.regs._PC) :
    Fetches xs ls := by
  intro i st label pos obs attempt
  obtain ⟨tid,pt,atPt,sel⟩ := selected i st label pos obs attempt
  exact holds.2.2.2 tid pt st.pre atPt sel

/-- All real paths project directly to the candidate relation, including
empty, blocked and failed prefixes. Keep every kernel index and the
actual source, including the intermediate machine state of each entry. -/
theorem Inputs.project (h : Inputs r D M C P Config)
    (path : RealPath M k s xs ks ls l t) (fetch : Fetches xs ls) :
    PathOf (atConfig r D P Config) k s xs ks (ls.map Prod.snd) l t := by
  induction path with
  | nil => exact .nil _ _
  | @cons a b _ _ _ st label _ _ _ eq action _ ih =>
    refine .cons eq ?_ (ih fun i a b x y => fetch (i+1) a b x y)
    obtain ⟨o,src⟩ := label
    obtain ⟨kind,source⟩ := h.source _ _ _ _ _ action
    intro valid
    refine ⟨fetch 0 st (o,src) rfl rfl,fun need => ?_⟩
    cases o with
    | none =>
      have atomic := h.kernel _ _ _ _ action
      exact .inr ⟨fun e => Bool.false_ne_true (kind.mpr e),atomic.1,atomic,source,
        h.restore _ _ _ _ action⟩
    | some c =>
      obtain ⟨n,cycle,env,_,el,el',same⟩ := h.shape _ _ _ _ _ action
      have cov := h.covered action valid (need (kind.mp rfl))
      have latest := readsLatest_of_cycle h.c2 action (h.single _ _ _ _ _ action) cov.1 cov.2
      have sail := sailCycle_of_label_isa_readsLatest Rat cycle
        (h.shape _ _ _ _ _ action).2.2.2.1 (h.isa _ _ _ _ _ action) latest
      exact .inl ⟨kind.mp rfl,n,cycle,env,same.symm,sail,el,el'⟩

/-- The whole-run adapter is needed only for a run-erased deployment
interface. The X witness, path and all observations refer to one execution. -/
theorem execution {X : LinuxK → State → Prop} (h : Inputs r D M C P Config)
    (runs : ExecutesPaths r.vvar r.vdso r.fa D r.main M X) {x : RealRun} (hx : D.Executes x) :
    ∃ k s xs ks ls l t, X k s ∧ RealPath M k s xs ks ls l t ∧
      x = runOf r.vvar r.vdso r.fa r.main s xs l ∧
      (Fetches xs ls → PathOf (atConfig r D P Config) k s xs ks (ls.map Prod.snd) l t) ∧
      (Configured Config xs ks → FetchesOK xs (ls.map Prod.snd) → Observed xs ls) := by
  obtain ⟨k,s,xs,ks,ls,l,t,start,path,eq⟩ := (runs x).mp hx
  exact ⟨k,s,xs,ks,ls,l,t,start,path,eq,h.project path,h.observed path⟩

/-- Specialize the one uninterrupted witness to all actual first returns.
The entry state is fixed before quantifying over paths. -/
theorem realTransfer {ret : VA} {N : Nat} {W : List RunStep → VA → Prop}
    {post : LinuxK → State → Prop} (h : Inputs r D M C P Config)
    (pureRun : progress r.main N ret W (post k) k s)
    (valid : Config k s) (cover : Coverage r.main P Config k s ret)
    (stable : StableWrites W)
    (observe : ∀ z l t, CardReturned ret z → CardReturned ret t →
      Same P k z l t → post k z → post l t) :
    ∃ ps refK refO z, PathOf (user r.main) k s ps refK refO k z ∧
      ps.length ≤ N ∧ CardReturned ret z ∧ (∀ p ∈ ps, ¬ CardReturned ret p.pre) ∧
      post k z ∧ boundedWrites W ps ∧
      ∀ xs ks ls l t, RealPath M k s xs ks ls l t → Fetches xs ls →
        CardReturned ret t → (∀ a ∈ xs, ¬ CardReturned ret a.pre) →
        Observed xs ls ∧ Matches P k ps xs ks (ls.map Prod.snd) ∧ Same P k z l t ∧
          post l t ∧ attempts W xs (ls.map Prod.snd) := by
  obtain ⟨ps,rk,ro,z,path,len,last,early,result,writes,all⟩ :=
    transfer (r := r) (D := D) (post := post) pureRun valid cover stable observe
  refine ⟨ps,rk,ro,z,path,len,last,early,result,writes,?_⟩
  intro xs ks ls l t actual fetch finish first
  obtain ⟨cfg,ok,matched⟩ := all _ _ _ _ _ (h.project actual fetch) finish first
  exact ⟨h.observed actual cfg ok,matched⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
