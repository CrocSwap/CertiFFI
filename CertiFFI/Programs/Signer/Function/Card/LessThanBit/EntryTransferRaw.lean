/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferHistory
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryWindow
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvJoin

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open Sail IsaWitness.Std OSWitness.Contract OSWitness.Machine OSWitness.Standard
open OSWitness.Linux OSWitness.Deploy OSWitness.Deploy.MemLink
set_option autoImplicit false

private theorem before_wake {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {real : Type} [SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main i j : Nat} {s0 a : State} {kS : LinuxK}
    {seq : List RunStep} {raw : List LinuxK} {cyc : List RunStep → Nat → RunStep → Prop}
    {st : RunStep} {ka kp kt : LinuxK}
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq raw)
    (atStep : seq[j]? = some st) (idx : ownIdx main seq j = i)
    (ends : SegEnds main s0 seq raw i ka a kp st.pre)
    (chain : EnvChain (linuxOS vvar vdso fa) D (tidOf main) ka a kp st.pre)
    (wake : WakeStep (linuxOS vvar vdso fa) tidOf kp kt st) :
    ∃ m u k, 0 < m ∧ EnvSeg seq (m + 1) j ∧ seq[m]? = some u ∧
        u.n = main ∧ u.env = false ∧ u.post = a ∧ raw[m]? = some k ∧ raw[m+1]? = some ka ∧
        EntryStep real u.pre a ∧ (linuxOS vvar vdso fa).Event u.pre a k (tidOf main) (.block ka) := by
  obtain ⟨_, _, ⟨steps, _⟩, ⟨first, start, cycle, regs⟩, thread, _, _, level⟩ := run
  obtain ⟨own, _, _, _, _, above, _⟩ := wake
  obtain ⟨_, preRegs⟩ := envChain_regs chain
  rw [preRegs] at above
  rcases ends with ⟨_, _, rfl, _⟩ |
      ⟨m, n, u, v, seg, hu, ou, hv, ov, iv, after, rfl, _⟩
  · rw [← regs] at above
    exact absurd (level _ _ start cycle).1 above
  have eq := History.ownIdx_unique hv (thread _ _ hv) ov atStep (thread _ _ atStep) own
    (iv.trans idx.symm)
  subst n
  have action := steps m u hu
  cases kind : u.kind with
  | cycle => exact absurd (level _ _ hu kind).2 above
  | atomic r w y sp =>
    have positive : 0 < m := by
      cases m with
      | succ => omega
      | zero =>
        cases Option.some.inj (start.symm.trans hu)
        rw [cycle] at kind
        cases kind
    rw [kind] at action
    obtain ⟨⟨k, l, hk, hl, law⟩, _⟩ := action
    cases Option.some.inj (hl.symm.trans after)
    rcases law with kernel | priorWake | (env | env)
    · obtain ⟨_, _, _, _, _, _, t, enter, result, _⟩ := kernel
      rcases result with resume | ⟨event, same⟩
      · exact absurd (event_resume resume).1.1 above
      subst t
      rw [thread _ _ hu] at event
      exact ⟨m, u, k, positive, seg, hu, thread _ _ hu, ou, rfl, hk, hl, enter, event⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, ret, _⟩ := priorWake
      exact absurd (returnAs_resume ret).1.1 above
    · exact absurd (ou.symm.trans env.1) (by decide)
    · exact absurd (ou.symm.trans env.1) (by decide)

/-- Bind a successor EL0 view to its raw action. Keep the actual cycle
predicate with its raw index. At a non-cycle step retain the kernel or
wake law and the resume invariant on the same post-record. A wake requires a
preceding block in this suffix, separated only by environment steps. -/
theorem prior_action {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {real : Type} [SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main i : Nat} {x : RealRun} {s0 t : State} {kS : LinuxK}
    {seq : List RunStep} {raw vs : List LinuxK} {cyc : List RunStep → Nat → RunStep → Prop}
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq raw)
    (view : SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq raw vs)
    (pos : sufPrev main s0 seq (i + 1) = some t) (el : t.regs.PSTATE.EL = 0#2) :
    ∃ j st a ka kp kt, seq[j]? = some st ∧ st.n = main ∧ st.env = false ∧
      ownIdx main seq j = i ∧ st.post = t ∧
      sufPrev main s0 seq i = some a ∧ vs[i]? = some ka ∧
      raw[j]? = some kp ∧ raw[j+1]? = some kt ∧ vs[i+1]? = some kt ∧
      SegEnds main s0 seq raw i ka a kp st.pre ∧
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) ka a kp st.pre ∧
      ((st.kind = .cycle ∧ cyc seq j st ∧ st.pre.regs.PSTATE.EL = 0#2 ∧ kt = kp) ∨
        ((KernelStep (linuxOS vvar vdso fa) real tidOf kp kt st ∨
          (WakeStep (linuxOS vvar vdso fa) tidOf kp kt st ∧
           ∃ m u k, 0 < m ∧ EnvSeg seq (m + 1) j ∧ seq[m]? = some u ∧
             u.n = main ∧ u.env = false ∧ u.post = a ∧ raw[m]? = some k ∧ raw[m+1]? = some ka ∧
             EntryStep real u.pre a ∧ (linuxOS vvar vdso fa).Event u.pre a k (tidOf main) (.block ka))) ∧
         linuxResumeInv t kt (tidOf main))) := by
  obtain ⟨a, ka, kp, p, kt, prev, before, after, ends, chain, _⟩ := prior_cases view pos el
  have ⟨len, _, ⟨steps, _⟩, _, thread, _, stutter, level⟩ := run
  obtain ⟨_, _, j, st, atStep, own, idx, pre, rfl⟩ := History.segEnds_positions thread ends
  have mainEq := thread j st atStep
  have post := History.post_at_ownIdx atStep mainEq own
  rw [idx] at post
  have same : st.post = t := Option.some.inj (post.symm.trans pos)
  have recEq : raw[j+1]? = some kt := by
    have lt := (List.getElem?_eq_some_iff.mp atStep).choose
    have bound : j + 1 < raw.length := by
      change raw.length = seq.length + 1 at len
      omega
    have h := List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩
    have agree := History.segStart_record (i := i + 1) view
      (.inr ⟨j, st, atStep, mainEq, own, by rw [idx], h⟩)
    exact h.trans (agree.symm.trans after)
  refine ⟨j, st, a, ka, kp, kt, atStep, mainEq, own, idx, same, prev, before,
    pre, recEq, after, ends, chain, ?_⟩
  have action := steps _ _ atStep
  cases kind : st.kind with
  | cycle =>
    rw [kind] at action
    exact .inl ⟨rfl, action.2, (level j st atStep kind).1,
      Option.some.inj (recEq.symm.trans (stutter _ _ _ atStep kind pre))⟩
  | atomic r w y sp =>
    rw [kind] at action
    obtain ⟨⟨k, l, hk, hl, law⟩, _⟩ := action
    cases Option.some.inj (hk.symm.trans pre)
    cases Option.some.inj (hl.symm.trans recEq)
    right
    subst t
    rw [← mainEq]
    rcases law with kernel | wake | (env | env)
    · refine ⟨.inl kernel, ?_⟩
      obtain ⟨_, _, _, _, _, _, u, enter, result, _⟩ := kernel
      rcases result with resume | ⟨_, eq⟩
      · exact event_resume resume
      · rw [eq] at el
        exact absurd el enter.2.2
    · refine ⟨.inr ⟨wake, ?_⟩, ?_⟩
      · rw [mainEq]
        exact before_wake run atStep idx ends chain wake
      obtain ⟨_, _, _, _, _, _, _, _, _, _, ret, _⟩ := wake
      exact returnAs_resume ret
    · exact absurd (own.symm.trans env.1) (by decide)
    · exact absurd (own.symm.trans env.1) (by decide)

/-- A suffix from a selected projection cycle cannot begin with a wake,
even if it has a valid one-step SuffixViewAt as in wake_pair. -/
theorem no_first_wake {O : OSContract} {real : Type} [SailReal real]
    {D : DeploymentConstraints O} {tidOf : Nat → O.Tid} {main : Nat}
    {s0 : State} {kS k k' : O.K} {seq : List RunStep} {ks : List O.K}
    {cyc : List RunStep → Nat → RunStep → Prop} {st : RunStep}
    (first : seq[0]? = some st) (wake : WakeStep O tidOf k k' st) :
    ¬ SeqRunKFromWith O real D tidOf cyc main s0 kS seq ks := by
  rintro ⟨_, _, _, ⟨u, hu, cycle, _⟩, _⟩
  cases Option.some.inj (hu.symm.trans first)
  obtain ⟨_, _, _, _, atomic, _⟩ := wake
  rw [cycle] at atomic
  cases atomic

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
