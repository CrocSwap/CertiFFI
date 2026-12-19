/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Cycles
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws
open CertiFFI.Programs.Signer.Function.Card.LessThanBit

theorem preList (n : Nat) (u : State) (xs : List State) :
    (edges n u xs).map RunStep.pre = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [edges,action,ih]

theorem beforeEdge (n : Nat) {s xs u} (p : Steps s xs u) {i st}
    (h : (edges n u xs)[i]? = some st) :
    sufPrev n s (edges n u xs) i = some st.pre := by
  have lt : i < xs.length := by
    rw [← count n u xs]; exact (List.getElem?_eq_some_iff.mp h).choose
  have eq : sufPrev n s (edges n u xs) i = (s :: threadStates (edges n u xs) n)[i]? := by
    cases i <;> rfl
  rw [eq,states n p,List.getElem?_append_left lt,← preList n u xs,List.getElem?_map,h]
  rfl

theorem sameSegment (n : Nat) {s xs u} (p : Steps s xs u)
    {K : Type} {ks : List K} {i ka a kb b}
    (seg : SegEnds n s (edges n u xs) ks i ka a kb b) : ka = kb ∧ a = b := by
  have bound : ∀ {j st}, (edges n u xs)[j]? = some st → j ≤ xs.length := by
    intro j st h
    rw [← count n u xs]; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp h).choose
  rcases seg with ⟨_,ha,rfl,j,st,env,h,_,hb,rfl⟩ |
    ⟨pr,j,stp,st,env,hp,_,h,_,_,ha,rfl,hb,rfl⟩
  · have e := noEnv n env (bound h)
    subst j
    exact ⟨Option.some.inj (ha.symm.trans hb), Option.some.inj (beforeEdge n p h)⟩
  · have e := noEnv n env (bound h)
    subst j
    refine ⟨Option.some.inj (ha.symm.trans hb),?_⟩
    have t := beforeEdge n p h
    rw [sufPrev,threadStates,asList,List.getElem?_map,hp] at t
    exact Option.some.inj t

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
