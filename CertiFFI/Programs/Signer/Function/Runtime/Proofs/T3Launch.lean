/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Three
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3View
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Generic.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

open IsaWitness.Release.Export.T3NLaunch
open IsaWitness.Std.MemModel.Bridge
open CertiFFI.Generic.Card.T3N

private theorem own {a : Setup} {k : LinuxK} {s t : State} {E : RealRun → Prop}
    (el : s.regs.PSTATE.EL = 0#2) (h : Step Rat s t) :
    OwnStep a.r.os Rat (a.deploy E) (a.r.tidOf a.r.main) k s k t :=
  ⟨k,s,.done ⟨rfl,rfl⟩,.inl ⟨step_run h,el,h.guards.1,rfl⟩⟩

theorem never_launch (a : Setup) (k : LinuxK)
    (fa : a.r.fa = CertiFFI.Generic.Deploy.Seccomp.seccompFa)
    (cfg : LaunchCfgK (V1.v1LaunchCfg a.path a.fp) k (a.r.tidOf a.r.main))
    (img : ImageAtLaunch a.r k launch)
    (init : a.r.os.launch.init launch k (a.r.tidOf a.r.main))
    (scope : ∀ {p q : State}, Step Rat p q → ∀ e ∈ q.events.toList.drop p.events.size,
      Thread.InRange e ∧ FetchOnly e)
    (finish : ∀ u v t, Step Rat launch u → Step Rat u v → Step Rat v t →
      ∃ kf p out, let x := runN a.r.main launch [u,v,t] out
                  EnvChain a.r.os (a.deploy (· = x)) (a.r.tidOf a.r.main) k t kf p ∧
                    a.r.os.Output kf = out) :
    ∃ n : Never, n.OK a ∧ C2At a.r.os (a.deploy (· = n.run a)) a.chip (n.proj a) ∧
      (∀ c ∈ n.obs, c.trace.singleThreaded) ∧ n.post.length = 3 := by
  obtain ⟨u,v,t,h,j,l⟩ := launchSteps Rat
  obtain ⟨kf,p,out,env,ho⟩ := finish u v t h j l
  have view := view_three a k k k k kf launch u v t p out
    ⟨launch,by simp [runN],init⟩
    ⟨own (a := a) el0_launch h, own (a := a) h.guards.1 j,
     own (a := a) j.guards.1 l, env⟩ ho
  obtain ⟨n,eq,ok,c2,st⟩ := never_three a k _ out fa cfg img replay_launch bare_launch
    el0_launch h j l scope view
  refine ⟨n,ok,c2,st,?_⟩
  have he := congrArg (fun x => x.states a.r.main) eq
  simp only [Never.run, runN, ↓reduceIte] at he
  rw [he]
  rfl

end CertiFFI.Programs.Signer.Runtime.T3
