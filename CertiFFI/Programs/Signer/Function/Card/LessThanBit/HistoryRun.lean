/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SuffixViewAt
public import OSWitness.Deploy.MemLink.Interface

/-! Use the same step conversion on the launch and suffix views. -/
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open OSWitness.Deploy.MemLink
open IsaWitness.Std (State)

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat} {seq : List RunStep} {ks : List O.K}
  {cyc : List RunStep → Nat → RunStep → Prop} {x : RealRun}

/-- Keep the same pair of kernel records for each of the four own-step
cases and the environment case. -/
private theorem steps {init : PhysMem}
    (sc : SCRunWith (cyc seq) (fun i st => ∃ k k', ks[i]? = some k ∧ ks[i + 1]? = some k' ∧
      (KernelStep O real tidOf k k' st ∨ WakeStep O tidOf k k' st ∨
        EnvAtomicStep O D tidOf k k' st)) init seq)
    (thread : ∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.n = main)
    (cycle : ∀ (i : Nat) (st : RunStep) (k : O.K), seq[i]? = some st → st.kind = .cycle →
      ks[i]? = some k → ks[i + 1]? = some k)
    (el : ∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.kind = .cycle →
      st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2)
    (sail : ∀ i st, cyc seq i st → SailCycleV42 real st.pre st.post) :
    ∀ i st ka kb, seq[i]? = some st → ks[i]? = some ka →
      ks[i + 1]? = some kb → StepOK O real D (tidOf main) ka kb st := by
  have step := sc.1
  intro i st ka kb hi ha hb
  have he := step i st hi
  have ht := thread i st hi
  cases h : st.kind with
  | cycle =>
    rw [h] at he
    have eq := (hb.symm.trans (cycle i st ka hi h ha))
    exact .inr ⟨he.1, .inl ⟨sail i st he.2, (el i st hi h).1, (el i st hi h).2, Option.some.inj eq⟩⟩
  | atomic r w y sp =>
    rw [h] at he
    obtain ⟨⟨a, b, hka, hkb, cases'⟩, -⟩ := he
    cases Option.some.inj (ha.symm.trans hka)
    cases Option.some.inj (hb.symm.trans hkb)
    rcases cases' with ⟨env, -, -, -, -, -, t, entry, ev, -⟩ |
        ⟨env, -, -, -, -, priv, u, v, saved, wake, ret, -⟩ |
        (⟨env, -, -, -, -, eff, -, -, same, saved, -⟩ | ⟨env, record, arrives, -⟩)
    · rw [ht] at ev
      rcases ev with resume | ⟨block, post⟩
      · exact .inr ⟨env, .inr (.inl ⟨t, entry, resume⟩)⟩
      · exact .inr ⟨env, .inr (.inr (.inl ⟨t, entry, block, post⟩))⟩
    · rw [ht] at saved ret
      exact .inr ⟨env, .inr (.inr (.inr ⟨priv, u, saved, .inl ⟨v, wake, ret⟩⟩))⟩
    · rw [ht] at eff saved
      exact .inl ⟨env, .inl ⟨eff, same, saved⟩⟩
    · exact .inl ⟨env, .inr ⟨record, arrives⟩⟩

/-- Build the indexed suffix before establishing any start or body condition. -/
theorem suffixView {s0 : State} {kS kf : O.K}
    (run : SeqRunKFromWith O real D tidOf cyc main s0 kS seq ks)
    (sail : ∀ i st, cyc seq i st → SailCycleV42 real st.pre st.post)
    (suffix : (threadStates seq main).map userSide <:+ (x.states main).map userSide)
    (last : ks.getLast? = some kf) (out : O.Output kf = x.output) :
    ∃ vs, SuffixViewAt O real D tidOf main x s0 kS seq ks vs := by
  obtain ⟨hl, hk, sc, ⟨fst, hf, -, hr⟩, thread, -, cycle, el⟩ := run
  have ok := steps sc thread cycle el sail
  obtain ⟨-, mem0, mem, regs⟩ := sc
  obtain ⟨vs, len, zero, atView, own, kl, sl, k, p, hkl, hsl, env, hlast⟩ :=
    seqView_coreW O real D (tidOf main) main seq (SegEnds main s0 seq ks)
      ks s0 kS hl hk thread ok
      (fun i a b ha hb =>
        ⟨(regs i (i+1) a b ha hb (Nat.lt_succ_self i)
          ((thread i a ha).trans (thread _ b hb).symm) (by intros; omega)).symm,
          (mem i a b ha hb).symm⟩)
      (fun st hs => by
        cases Option.some.inj (hf.symm.trans hs)
        exact ⟨hr.symm, (mem0 fst hf).symm⟩)
      (fun j st kb seg hj he hk' => .inl ⟨rfl, hk, rfl, j, st, seg, hj, he, hk', rfl⟩)
      (fun pr j prev st ka kb seg hp he hj he' ha hb =>
        .inr ⟨pr, j, prev, st, seg, hp, he, hj, he', rfl, ha, rfl, hb, rfl⟩)
  rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel] at last
  rw [← Option.some.inj (hlast.symm.trans last)] at out
  exact ⟨vs, suffix, hk, len, zero, atView, own,
    kl, sl, k, p, hkl, hsl, env, out⟩

/-- Keep the indexed kernel correspondence when projecting the full run.
The terminal environment chain is part of this same projection, including
when the run has no own steps. -/
theorem wholeView {k0 kf : O.K}
    (launch : LaunchK O tidOf main x k0)
    (run : SeqRunKWith O real D tidOf cyc main x k0 seq ks)
    (sail : ∀ i st, cyc seq i st → SailCycleV42 real st.pre st.post)
    (states : (threadStates seq main).map userSide = (x.states main).map userSide)
    (last : ks.getLast? = some kf) (out : O.Output kf = x.output) :
    ∃ vs, CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
        O real D tidOf main x k0 (threadStates seq main) vs ∧
      ∀ i b, (threadStates seq main)[i]? = some b → ViewAt O main seq ks vs i b := by
  obtain ⟨hl, hk, sc, starts, thread, _, cycle, el⟩ := run
  have ok := steps sc thread cycle el sail
  obtain ⟨_, mem0, mem, regs⟩ := sc
  obtain ⟨a, ha, _⟩ := id launch
  obtain ⟨vs, len, zero, atView, own, kl, sl, k, p, hkl, hsl, env, hlast⟩ :=
    seqView_coreIdx O real D (tidOf main) main seq ks {a with mem := x.init} k0 hl hk thread ok
      (fun i u v hu hv =>
        ⟨(regs i (i + 1) u v hu hv (Nat.lt_succ_self i)
          ((thread i u hu).trans (thread _ v hv).symm) (by intros; omega)).symm,
          (mem i u v hu hv).symm⟩)
      (fun st hs => by
        have start := starts.1 0 st a hs (by rw [thread _ _ hs, ha]) (by intros; omega)
        exact ⟨start.symm, (mem0 st hs).symm⟩)
  have prev (i : Nat) : prevState x main (threadStates seq main) i =
      ({a with mem := x.init} :: threadStates seq main)[i]? := by
    cases i with
    | zero =>
      change (x.start main).map (fun t => {t with mem := x.init}) = some {a with mem := x.init}
      rw [ha]; rfl
    | succ => rfl
  rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel] at last
  rw [← Option.some.inj (hlast.symm.trans last)] at out
  refine ⟨vs, ⟨launch, states, len, zero, ?_, kl, sl, k, p, hkl, (prev _).trans hsl, env, out⟩,
    atView⟩
  intro i s s' ka kb hp
  rw [prev] at hp
  exact own i s s' ka kb hp

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
