/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.MemLink.Proof
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SuffixViewAt
public import OSWitness.Deploy.MemLink.Proof

@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.OS.MemLink
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std (State)

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat}

/-- The first recorded return selects one suffix. Its start predicate and
the indexed view refer to the very same states and kernel records. -/
theorem trustVS_of_link {C : ChipMemConfig} {P : CycleProj} {r : VA}
    {Start : RealRun → State → O.K → List RunStep → List O.K → Prop}
    (hC : C2At O D C P) (hI : HwISAC O real D P) (hR : CovRange O D P)
    (hL : TrustLinkFrom O real D tidOf P main (sealPos P r) Start)
    (single : ExecSingleThread O D main) (x : RealRun) (hx : D.Executes x)
    (n : Nat) (hn : sealPos P r x = some n) :
    ∃ s0 kS seq ks vs, Start x s0 kS seq ks ∧
      SuffixViewAt O real D tidOf main x s0 kS seq ks vs := by
  obtain ⟨⟨c, hc, -⟩, -⟩ := sealPos_spec P r x n hn
  obtain ⟨kS, seq, ks, kf, start, run, suffix, last, out⟩ :=
    trust_of_linkFrom O real D tidOf main C P (sealPos P r) Start hC hI hR hL
      x hx n c hn hc (single x hx)
  obtain ⟨hl, hk, ⟨step, mem0, mem, regs⟩, ⟨fst, hf, -, hr⟩, thread, -, cycle, el⟩ := run
  have ok : ∀ i st ka kb, seq[i]? = some st → ks[i]? = some ka →
      ks[i + 1]? = some kb → StepOK O real D (tidOf main) ka kb st := by
    intro i st ka kb hi ha hb
    have he := step i st hi
    have ht := thread i st hi
    cases h : st.kind with
    | cycle =>
      rw [h] at he
      have eq := (hb.symm.trans (cycle i st ka hi h ha))
      exact .inr ⟨he.1, .inl ⟨he.2, (el i st hi h).1, (el i st hi h).2, Option.some.inj eq⟩⟩
    | atomic r w y sp =>
      rw [h] at he
      obtain ⟨⟨a, b, hka, hkb, cases'⟩, -⟩ := he
      cases Option.some.inj (ha.symm.trans hka)
      cases Option.some.inj (hb.symm.trans hkb)
      rcases cases' with ⟨env, -, -, -, -, -, t, entry, ev, -⟩ |
          ⟨env, -, -, -, -, priv, u, v, saved, wake, ret, -⟩ |
          ⟨env, -, -, -, -, eff, -, -, same, saved, -⟩
      · rw [ht] at ev
        rcases ev with resume | ⟨block, post⟩
        · exact .inr ⟨env, .inr (.inl ⟨t, entry, resume⟩)⟩
        · exact .inr ⟨env, .inr (.inr (.inl ⟨t, entry, block, post⟩))⟩
      · rw [ht] at saved ret
        exact .inr ⟨env, .inr (.inr (.inr ⟨priv, u, v, saved, wake, ret⟩))⟩
      · rw [ht] at eff saved
        exact .inl ⟨env, eff, same, saved⟩
  obtain ⟨vs, len, zero, atView, own, kl, sl, k, p, hkl, hsl, env, hlast⟩ :=
    seqView_coreW O real D (tidOf main) main seq (SegEnds main c.start seq ks)
      ks c.start kS hl hk thread ok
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
  exact ⟨c.start, kS, seq, ks, vs, start, suffix, hk, len, zero, atView, own,
    kl, sl, k, p, hkl, hsl, env, out⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
