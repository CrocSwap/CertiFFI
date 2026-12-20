/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Keep actual steps so later permissions can depend on the allocation return. -/
structure Segment (main : Nat) (k : LinuxK) (ret : VA) (W : List RunStep → VA → Prop)
    (n : Nat) (s t : State) (xs : List RunStep) : Prop where
  path : ∃ ks os, PathOf (user main) k s xs ks os k t
  len : xs.length ≤ n
  first : ∀ st ∈ xs, ¬ CardReturned ret st.pre
  writes : boundedWrites W xs

namespace Segment
variable {main i j : Nat} {k : LinuxK} {s t u : State} {ret : VA}
  {W V : List RunStep → VA → Prop} {xs ys : List RunStep}

private theorem chain {a b c : LinuxK} {ks os ls ps}
    (p : PathOf (user main) a s xs ks os b t)
    (q : PathOf (user main) b t ys ls ps c u) :
    ∃ ms ns, PathOf (user main) a s (xs ++ ys) ms ns c u := by
  induction p with
  | nil => exact ⟨_,_,q⟩
  | cons pre one _ ih =>
    obtain ⟨_,_,tail⟩ := ih q
    exact ⟨_,_,.cons pre one tail⟩

private theorem writes_append (a : boundedWrites W xs)
    (b : boundedWrites (fun p => W (xs ++ p)) ys) : boundedWrites W (xs ++ ys) := by
  intro left st right split v low diff
  rcases List.append_eq_append_iff.mp split with ⟨mid,rfl,rfl⟩ | ⟨mid,rfl,eq⟩
  · exact b mid st right rfl v low diff
  · cases mid with
    | nil => simpa using b [] st right eq.symm v low diff
    | cons x tail =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact a left st tail rfl v low diff

theorem append (a : Segment main k ret W i s t xs)
    (b : Segment main k ret (fun p => W (xs ++ p)) j t u ys) :
    Segment main k ret W (i+j) s u (xs ++ ys) := by
  obtain ⟨_,_,p⟩ := a.path
  obtain ⟨_,_,q⟩ := b.path
  refine ⟨chain p q, by rw [List.length_append]; exact Nat.add_le_add a.len b.len,
    fun st mem => (List.mem_append.mp mem).elim (a.first st) (b.first st),
    writes_append a.writes b.writes⟩

theorem widen (a : Segment main k ret W i s t xs)
    (incl : ∀ p st z, xs = p ++ st :: z → ∀ v, W p v → V p v) :
    Segment main k ret V i s t xs := by
  refine ⟨a.path,a.len,a.first,?_⟩
  intro p st z eq v low diff
  obtain ⟨w,hw,tag⟩ := a.writes p st z eq v low diff
  exact ⟨w,incl p st z eq w hw,tag⟩

theorem finish {post : State → Prop} (a : Segment main k ret W i s t xs)
    (len : i ≤ j) (returned : CardReturned ret t) (out : post t) :
    progress main j ret W post k s := by
  obtain ⟨ks,os,p⟩ := a.path
  exact ⟨xs,ks,os,t,p,Nat.le_trans a.len len,returned,a.first,out,a.writes⟩

end Segment
end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
