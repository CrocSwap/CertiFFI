/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.MemLink.RunTrust
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Setup
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Never

open OSWitness.Deploy.MemLink (FirstAt)
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Card.OS.MemLink
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

variable {a : Setup} {n : Never} {x : RealRun} {P : CycleProj}

private theorem chain {O : OSContract} {A B : DeploymentConstraints O}
    {tid : O.Tid} {k k' : O.K} {s p : State}
    (h : EnvChain O A tid k s k' p) (same : A.envEffects = B.envEffects) :
    EnvChain O B tid k s k' p := by
  induction h with
  | done eq => exact .done eq
  | env eq step regs saved _ ih =>
    rw [same] at step
    exact .env eq step regs saved ih
  | arrive eq arrives _ ih => exact .arrive eq arrives ih

theorem Never.OK.pre (h : n.OK a) (E : RealRun → Prop) :
    CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data a.r.os Rat (a.deploy E)
      a.r.tidOf a.r.main (n.run a) n.k n.post n.ks ∧
    LaunchPin a.r.vvar a.r.vdso a.r.fa a.r.main (a.r.base + BitVec.ofNat 64 Facts.entryOff)
      (ImageAtLaunch a.r) (n.run a) n.k n.post n.ks := by
  obtain ⟨_, _, _, pin, view⟩ := h
  obtain ⟨hl, hu, hn, hi, hw, kl, sl, kf, p, hk, hs, he, ho⟩ := view
  refine ⟨⟨hl, hu, hn, hi, ?_, kl, sl, kf, p, hk, hs, chain he rfl, ho⟩, pin.pin n.ks⟩
  intro i s s' k k' h1 h2 h3 h4
  obtain ⟨kp, t, hc, hr⟩ := hw i s s' k k' h1 h2 h3 h4
  exact ⟨kp, t, chain hc rfl, hr⟩

theorem Never.OK.conditions (h : n.OK a) (hx : x ≠ n.run a)
    (ht : TraceOK a x P) (hs : SingleThread a.r.main x)
    (joint : C2At a.r.os (a.deploy (fun y => y = x ∨ y = n.run a)) a.chip
      (insertN P (n.run a) n.obs))
    (hit : ∃ j, FirstAt (insertN P (n.run a) n.obs) (a.image.sealRet a.r.base) x j) :
    RunConditions Rat (a.deploy (fun y => y = x ∨ y = n.run a)) a.r.main a.image
      a.r.base a.chip (insertN P (n.run a) n.obs) := by
  have hn (i : Nat) :
      (insertN P (n.run a) n.obs).obs (n.run a) i = (n.proj a).obs (n.run a) i := by
    unfold Never.proj
    rw [insertN_obs, insertN_obs]
  obtain ⟨_, trace, miss, _, _⟩ := h
  constructor
  · exact joint
  · intro y hy i c hc
    change y = x ∨ y = n.run a at hy
    rcases hy with rfl | rfl
    · rw [insertN_ne P hx] at hc
      exact ht.1 _ rfl i c hc
    · rw [hn] at hc
      exact trace.1 _ rfl i c hc
  · intro y hy i c hc
    change y = x ∨ y = n.run a at hy
    rcases hy with rfl | rfl
    · rw [insertN_ne P hx] at hc
      exact ht.2 _ rfl i c hc
    · rw [hn] at hc
      exact trace.2 _ rfl i c hc
  · intro y hy
    change y = x ∨ y = n.run a at hy
    rcases hy with rfl | rfl
    · exact hs
    · exact runN_single a.r.main
  · intro y hy none
    simp only [runImage] at none
    change y = x ∨ y = n.run a at hy
    rcases hy with rfl | rfl
    · obtain ⟨j, hj⟩ := hit
      rw [sealPos_eq_some_iff.mpr hj] at none
      contradiction
    · exact miss.guard

end CertiFFI.Programs.Signer.Runtime.T3
