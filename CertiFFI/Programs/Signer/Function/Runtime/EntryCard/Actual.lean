/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Transfer
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Actual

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

/-- Physical obligations remain separate. In particular the Sail cycle
is not inferred from reads-latest, nor is actual source attribution
inferred from a projected run. -/
structure Inputs (r : LaunchRecord) (D : DeploymentConstraints r.os) (M : RealSys)
    (C : ChipMemConfig) (P : VA → Prop) (Config : LinuxK → State → Prop) : Prop where
  shape : AdequateShape r.main M
  isa : AdequateIsa Rat M
  sail : AdequateSail Rat M
  kernel : AdequateKernel r.vvar r.vdso r.fa Rat D r.tidOf r.main M
  source : AdequateObs r.vvar r.vdso r.fa Rat D r.tidOf M
  fetch : ∀ k st label l, M.step k st label l → FetchAttempt st label.2
  c2 : RealC2 M C
  single : ∀ k st c src l, M.step k st (some c,src) l → c.trace.singleThreaded
  coverage : CycleCoverage M
  restore : ∀ k st src l, M.step k st (none,src) l → Restores P Config k st src l

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {M : RealSys}
  {C : ChipMemConfig} {P : VA → Prop} {Config : LinuxK → State → Prop}
  {k l : LinuxK} {s t : State} {xs : List RunStep} {ks : List LinuxK}
  {ls : List (Option CycleObs × Source)}

theorem Inputs.adequate (h : Inputs r D M C P Config) :
    Adequate r.vvar r.vdso r.fa Rat D r.tidOf r.main M :=
  Seal.Paths.adequateOfSteps (r := r) C h.shape h.isa h.sail h.kernel h.source h.c2 h.single
    (fun a b c d e hit => (h.coverage a b c d e hit).1)
    (fun a b c d e hit => (h.coverage a b c d e hit).2)

/-- Retain hardware and memory evidence at each raw observed cycle. -/
@[expose] def Observed (xs : List RunStep) (ls : List (Option CycleObs × Source)) : Prop :=
  ∀ (i : Nat) st c src, xs[i]? = some st → ls[i]? = some (some c,src) →
    src = .user ∧ Label st (some c) ∧ PointwiseHwISAC Rat c ∧
    ReadsLatest c ∧ Thread.CoveredTTW Thread.armCls c.trace.log ∧
    (∀ e ∈ c.trace.log, Thread.InRange e)

theorem Inputs.observed (h : Inputs r D M C P Config)
    (path : RealPath M k s xs ks ls l t) : Observed xs ls := by
  intro i st c src pos label
  obtain ⟨a,b,o,source,_,_,eq,action⟩ := real_step path pos
  cases Option.some.inj (eq.symm.trans label)
  exact ⟨(h.source _ _ _ _ _ action).1.mp rfl,(h.shape _ _ _ _ _ action).2.2.2.1,
    h.isa _ _ _ _ _ action,h.adequate.mem _ _ _ _ _ action,h.coverage _ _ _ _ _ action⟩

/-- All real paths project directly to the candidate relation, including
empty, blocked and failed prefixes. Keep every kernel index and the
actual source, including the intermediate machine state of each entry. -/
theorem Inputs.project (h : Inputs r D M C P Config)
    (path : RealPath M k s xs ks ls l t) :
    PathOf (atConfig r D P Config) k s xs ks (ls.map Prod.snd) l t := by
  induction path with
  | nil => exact .nil _ _
  | @cons a b _ _ _ st label _ _ _ eq action _ ih =>
    refine .cons eq ?_ ih
    obtain ⟨o,src⟩ := label
    obtain ⟨kind,source⟩ := h.source _ _ _ _ _ action
    intro _
    refine ⟨?_,h.fetch _ _ _ _ action⟩
    cases o with
    | none =>
      have atomic := h.kernel _ _ _ _ action
      exact .inr ⟨fun e => Bool.false_ne_true (kind.mpr e),atomic.1,atomic,source,
        h.restore _ _ _ _ action⟩
    | some c =>
      obtain ⟨n,cycle,env,_,el,el',same⟩ := h.shape _ _ _ _ _ action
      exact .inl ⟨kind.mp rfl,n,cycle,env,same.symm,h.sail _ _ _ _ _ action,el,el'⟩

/-- The whole-run adapter is needed only for a run-erased deployment
interface. The X witness, path and all observations refer to one execution. -/
theorem execution {X : LinuxK → State → Prop} (h : Inputs r D M C P Config)
    (runs : ExecutesPaths r.vvar r.vdso r.fa D r.main M X) {x : RealRun} (hx : D.Executes x) :
    ∃ k s xs ks ls l t, X k s ∧ RealPath M k s xs ks ls l t ∧
      x = runOf r.vvar r.vdso r.fa r.main s xs l ∧
      PathOf (atConfig r D P Config) k s xs ks (ls.map Prod.snd) l t ∧ Observed xs ls := by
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
      ∀ xs ks ls l t, RealPath M k s xs ks ls l t →
        CardReturned ret t → (∀ a ∈ xs, ¬ CardReturned ret a.pre) →
        Observed xs ls ∧ Matches P k ps xs ks (ls.map Prod.snd) ∧ Same P k z l t ∧
          post l t ∧ attempts W xs (ls.map Prod.snd) := by
  obtain ⟨ps,rk,ro,z,path,len,last,early,result,writes,all⟩ :=
    transfer (r := r) (D := D) (post := post) pureRun valid cover stable observe
  refine ⟨ps,rk,ro,z,path,len,last,early,result,writes,?_⟩
  intro xs ks ls l t actual finish first
  exact ⟨h.observed actual,(all _ _ _ _ _ (h.project actual) finish first).2⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
