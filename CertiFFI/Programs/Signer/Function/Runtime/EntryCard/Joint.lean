/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Cards
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Witness
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscAccess

/-! The entry, core, OS access and a bounded uninterrupted return coexist.
This does not assume a physical realization of the reference path. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Standard.V1ProcessFrame
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Card.Interrupt
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000

private theorem selfRun {P : VA → Prop} {cfg : LinuxK → State → Prop} {n : Nat}
    {k l : LinuxK} {s t : State} {xs : List RunStep} {ks : List LinuxK} {os : List Source}
    (path : PathOf (user n) k s xs ks os l t)
    (init : cfg k s) (all : Supported P cfg k xs) : Configured cfg xs ks ∧ cfg l t := by
  induction path with
  | nil => exact ⟨by intro i st m h; simp at h,init⟩
  | @cons k l _ _ _ st o rest _ _ eq step _ ih =>
    obtain ⟨_,_,_,_,rfl,cy,el,last⟩ := step
    have base : cfg k st.pre := eq.symm ▸ init
    have same : Same P k st.pre k st.pre := ⟨rfl,fun _ _ => rfl⟩
    have valid := ((all st (.head _)).cycle base k st base (.inl rfl) same.near cy el last).2.2
    obtain ⟨tail,fin⟩ := ih valid (fun p h => all p (.tail _ h))
    refine ⟨?_,fin⟩
    rintro (_|i) a m x y
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at x y
      subst a m
      exact base
    · exact tail i a m x y

def Exercised (r : LaunchRecord) (k : LinuxK) (s : State) (N : Nat) (ret : VA)
    (W : List RunStep → VA → Prop) (post : State → Prop) : Prop :=
  let cfg := entryConfig r (SignerFootprint r) (MachineProfile s)
  ∃ xs ks os t, PathOf (user r.main) k s xs ks os k t ∧ xs.length ≤ N ∧
    CardReturned ret t ∧ (∀ st ∈ xs, ¬ CardReturned ret st.pre) ∧ post t ∧ boundedWrites W xs ∧
    Supported (SignerFootprint r) cfg k xs ∧ Configured cfg xs ks ∧ cfg k t

private theorem exercise {r : LaunchRecord} {s : State} {k : LinuxK} {N : Nat} {ret : VA}
    {W : List RunStep → VA → Prop} {post : State → Prop}
    (initial : entryConfig r (SignerFootprint r) (MachineProfile s) k s ∧
      Coverage r.main (SignerFootprint r) (entryConfig r (SignerFootprint r) (MachineProfile s)) k s ret)
    (run : progress r.main N ret W post k s) : Exercised r k s N ret W post := by
  obtain ⟨xs,ks,os,t,path,len,done,first,out,writes⟩ := run
  have all := (coverage_iff_supported path done first).mp initial.2
  exact ⟨xs,ks,os,t,path,len,done,first,out,writes,all,selfRun path initial.1 all⟩

theorem comparatorJoint :
    ∃ r e k s, (XL r e k s ∧ OnCore s) ∧ InitialAccess r k s ∧
      Exercised r k s 35 e.ret (fun _ _ => False)
        (resultFrame r k s (SignerFootprint r) 0 (fun v => v = (e.a.lessThanBit e.b).toBitVec) k) := by
  obtain ⟨r,e,k,s,x,⟨i,chip⟩,access⟩ := entryAccessWitness
  exact ⟨r,e,k,s,⟨x,i,chip⟩,access,exercise (x.initial chip access) (lessThanBit r e k s x)⟩

theorem canonicalJoint :
    ∃ r e k s, (XI r e k s ∧ OnCore s) ∧ InitialAccess r k s ∧
      ∃ a, Warm a r e s ∧ Exercised r k s 140 e.ret (iscWrites r e a)
        (resultFrame r k s (iscFv r e.pa e.sp0) iscDepth (fun v => v.setWidth 8 = iscRes e.a) k) := by
  obtain ⟨r,e,k,s,x,⟨i,chip⟩,access⟩ := Canonical.iscEntryAccessWitness
  obtain ⟨a,w⟩ := x.runtime
  exact ⟨r,e,k,s,⟨x,i,chip⟩,access,a,w,exercise (x.initial chip access) (iscProgress r e k s x a w)⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
