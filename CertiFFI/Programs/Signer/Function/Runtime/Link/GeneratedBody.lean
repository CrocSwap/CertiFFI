/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Occurrence
open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Standard.V1ProcessFrame
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware
open IsaWitness.Std.UserView CertiFFI.Card.Rules.Std.UserView.Abi
open LinkConsumers

theorem atSegment (n : Nat) {s xs u} (p : Steps s xs u)
    {K : Type} {ks : List K} {i ka a kb b}
    (seg : SegEnds n s (edges n u xs) ks i ka a kb b) :
    sufPrev n s (edges n u xs) i = some b := by
  rcases seg with ⟨rfl,_,rfl,j,st,env,h,_,_,rfl⟩ |
    ⟨pr,j,stp,st,_,_,_,h,_,idx,_,_,_,rfl⟩
  · have lt := (List.getElem?_eq_some_iff.mp h).choose
    rw [count] at lt
    have e := noEnv n env (Nat.le_of_lt lt)
    subst j
    exact beforeEdge n p h
  · have lt := (List.getElem?_eq_some_iff.mp h).choose
    rw [count] at lt
    rw [own n (Nat.le_of_lt lt)] at idx
    subst i
    exact beforeEdge n p h

theorem atView {s xs u i a} (n : Nat) (p : Steps s xs u) :
    sufPrev n s (edges n u xs) i = some a ↔ (xs ++ [u])[i]? = some a := by
  rw [← states n p]
  cases i <;> rfl

theorem constantK {K : Type} {k l : K} {m seq i n}
    (h : SegStart n seq (List.replicate m k) i l) : k = l := by
  rcases h with ⟨_,e⟩ | ⟨_,_,_,_,_,_,e⟩ <;>
    rw [List.getElem?_replicate] at e <;> split at e <;> cases e <;> rfl

theorem body (r : LaunchRecord) (img : Image) (k : LinuxK) {s xs u} (p : Steps s xs u)
    (entries : ∀ (i : Nat) (e : State) a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret,
      (xs ++ [u])[i]? = some e → e.regs.PSTATE.EL = 0#2 →
      CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 (addr r Facts.lessThanBitOff) pa pb ret r.base img (userSide e) →
      Sealed r.base Facts.sealOff (userSide e) →
      (LinuxQuiet (r.tidOf r.main) (SignerFootprint r) k (userSide e) ∧ RseqCsIsolated (r.tidOf r.main) k) ∧
      ∀ (j : Nat) (t : State), i ≤ j → (xs ++ [u])[j]? = some t → t.regs.PSTATE.EL = 0#2 →
        (∀ (m : Nat) (a : State), i ≤ m → m < j → (xs ++ [u])[m]? = some a → ¬ CardReturned ret a) →
        CardEntryS (addr r Facts.lessThanBitOff) pa pb t ∧ ResidentX (addr r Facts.lessThanBitOff) pa pb t) :
    BodyAt r img s (edges r.main u xs) (List.replicate (xs.length+1) k) := by
  intro i e a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret he el hentry hseal
  obtain ⟨q,win⟩ := entries i e a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret ((atView _ p).mp he) el hentry hseal
  refine ⟨fun l h => ?_,fun j t w ht ht0 => ?_,?_⟩
  · cases constantK h; exact q
  · exact win j t w.1 ((atView _ p).mp ht) ht0 fun m a l h ha => w.2 m a l h ((atView _ p).mpr ha)
  · intro j ka a kb b le w seg elb
    have f := win j b le ((atView _ p).mp (atSegment _ p seg)) elb fun m c l h hc =>
      w.2 m c l (Nat.lt_succ_of_lt h) ((atView _ p).mpr hc)
    obtain ⟨rfl,rfl⟩ := sameSegment _ p seg
    exact ⟨f.1,f.2,rfl,fun _ => rfl,fun _ _ => rfl⟩

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
