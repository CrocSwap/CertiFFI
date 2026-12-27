/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.MemLink.RunTrust
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Splice
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealPos

open OSWitness.Deploy.MemLink (sealPos)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.OS.MemLink
open Sail IsaWitness.Std OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy

open IsaWitness.Std.UserView.Abi
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
variable {vvar vdso : OSWitness.Machine.VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real] {D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {F : OSWitness.Machine.VA → Prop} {base lb : BitVec 64}
  {img : Image} {sealOff : Nat}

open OSWitness.Deploy.MemLink OSWitness.Linux
variable {main : Nat} {P : CycleProj} {r : OSWitness.Machine.VA}
  {SealK : LinuxK → Prop} {AL : AllocLayout}

/-- At a never-sealing run the guard on real states rules out entries
on every agreeing view, including the launch state at index zero. -/
private theorem noEntry {x : RealRun} {ys : List State}
    (hys : ys.map userSide = (x.states main).map userSide)
    (hg : ∀ i s, prevState x main (x.states main) i = some s → ¬ Sealed lb sealOff (userSide s))
    (i : Nat) (s : State) (hs : prevState x main ys i = some s) :
    ¬ Sealed lb sealOff (userSide s) := by
  cases i with
  | zero => exact hg 0 s hs
  | succ i =>
    change ys[i]? = some s at hs
    have he := congrArg (fun t => t[i]?) hys
    simp only [List.getElem?_map, hs, Option.map_some] at he
    obtain ⟨s', hs', hu⟩ := Option.map_eq_some_iff.mp he.symm
    rw [← hu]
    exact hg (i + 1) s' hs'

private theorem assemble
    {Start : RealRun → State → LinuxK → List RunStep → List LinuxK → Prop}
    (L : RealRun → LinuxK → Prop)
    (unpack : ∀ x s0 kS seq ks, Start x s0 kS seq ks →
      (∃ k0 ys kp, PrefixView (linuxOS vvar vdso fa) real D tidOf main x s0 k0 ys kp ∧
        kp.getLast? = some kS ∧
        ys.length + (threadStates seq main).length = (x.states main).length ∧
        (∀ i s, i < ys.length → prevState x main ys i = some s → ¬ Sealed lb sealOff (userSide s)) ∧
        L x k0) ∧ TrustBodyRun vvar vdso fa tidOf main F base lb img sealOff s0 seq ks)
    (hM5 : ∀ x, D.Executes x → ∀ n, sealPos P r x = some n →
      ∃ s0 kS seq ks vs, Start x s0 kS seq ks ∧
        SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq ks vs)
    (hpreNone : ∀ x, D.Executes x → sealPos P r x = none →
      ∃ k0 ys ks, SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧ L x k0)
    (hguard : ∀ x, D.Executes x → sealPos P r x = none →
      ∀ i s, prevState x main (x.states main) i = some s → ¬ Sealed lb sealOff (userSide s)) :
    TrustVP vvar vdso fa real D tidOf main F base lb img sealOff (fun x k _ _ => L x k) := by
  intro x hx
  cases hpos : sealPos P r x with
  | none =>
    obtain ⟨k0, ys, ks, hv, hL⟩ := hpreNone x hx hpos
    refine ⟨k0, ys, ks, hv, hL, ?_⟩
    intro i s _ _ _ _ _ _ _ _ _ _ _ hs _ _ hseal
    exact absurd hseal (noEntry hv.2.1 (hguard x hx hpos) i s hs)
  | some n =>
    obtain ⟨s0, kS, seq, ks, vs, hstart, hv⟩ := hM5 x hx n hpos
    obtain ⟨⟨k0, ys, kp, hp, hk, hl, hg, hL⟩, hb⟩ := unpack x s0 kS seq ks hstart
    obtain ⟨ws, hw, ht⟩ := trustVBody_of_splice hp hk hl hg hb hv
    exact ⟨k0, ys ++ threadStates seq main, ws, hw, hL, ht⟩

/-- C2 on the existing residency form, for both outcomes of the recorded seal search. -/
theorem trustV_of_splice
    (hM5 : ∀ x, D.Executes x → ∀ n, sealPos P r x = some n →
      ∃ s0 kS seq ks vs,
        StartSeal vvar vdso fa real D tidOf main F base lb img sealOff SealK AL x s0 kS seq ks ∧
        SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq ks vs)
    (hpreNone : ∀ x, D.Executes x → sealPos P r x = none →
      ∃ k0 ys ks, SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks)
    (hguard : ∀ x, D.Executes x → sealPos P r x = none →
      ∀ i s, prevState x main (x.states main) i = some s → ¬ Sealed lb sealOff (userSide s)) :
    TrustV vvar vdso fa real D tidOf main F base lb img sealOff := by
  apply trustV_of_trustVP
  refine assemble (fun _ _ => True) ?_ hM5 ?_ hguard
  · rintro x s0 kS seq ks ⟨-, -, ⟨k0, ys, kp, hp, hk, hl, hg⟩, hb⟩
    exact ⟨⟨k0, ys, kp, hp, hk, hl, hg, trivial⟩, hb⟩
  · intro x hx hn
    obtain ⟨k0, ys, ks, hv⟩ := hpreNone x hx hn
    exact ⟨k0, ys, ks, hv, trivial⟩

/-- Launched C2. The start predicate must supply the launch pin inside
the same prefix existential. The pin at index zero is unchanged by append. -/
theorem trustVL_of_splice
    {entryPC : OSWitness.Machine.VA} {AtLaunch : LinuxK → State → Prop}
    {Start : RealRun → State → LinuxK → List RunStep → List LinuxK → Prop}
    (unpack : ∀ x s0 kS seq ks, Start x s0 kS seq ks →
      (∃ k0 ys kp, PrefixView (linuxOS vvar vdso fa) real D tidOf main x s0 k0 ys kp ∧
        kp.getLast? = some kS ∧
        ys.length + (threadStates seq main).length = (x.states main).length ∧
        (∀ i s, i < ys.length → prevState x main ys i = some s → ¬ Sealed lb sealOff (userSide s)) ∧
        LaunchPin vvar vdso fa main entryPC AtLaunch x k0 ys kp) ∧
      TrustBodyRun vvar vdso fa tidOf main F base lb img sealOff s0 seq ks)
    (hM5 : ∀ x, D.Executes x → ∀ n, sealPos P r x = some n →
      ∃ s0 kS seq ks vs, Start x s0 kS seq ks ∧
        SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq ks vs)
    (hpreNone : ∀ x, D.Executes x → sealPos P r x = none →
      ∃ k0 ys ks, SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧
        LaunchPin vvar vdso fa main entryPC AtLaunch x k0 ys ks)
    (hguard : ∀ x, D.Executes x → sealPos P r x = none →
      ∀ i s, prevState x main (x.states main) i = some s → ¬ Sealed lb sealOff (userSide s)) :
    TrustVL vvar vdso fa real D tidOf main F base lb img sealOff entryPC AtLaunch :=
  -- LaunchPin reads only the launch state and k. Its two list arguments reduce away at index zero.
  assemble (fun x k => LaunchPin vvar vdso fa main entryPC AtLaunch x k [] [])
    unpack hM5 hpreNone hguard

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
