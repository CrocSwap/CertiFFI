/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ByteAccess
public import CertiFFI.Card.Walk.SimdRun
/-! Count mixed instructions and keep the same retirement evidence at every site. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

open OSWitness.Standard.SealStep

structure Log (plan : AccessPlan) (E : Env) (P : VA → Prop) (n : Nat) (s t : State) : Prop where
  run : Simd.Run E n s t
  visits : ∀ main k, ∃ xs ks os, PathOf (cycleEdge main) k s xs ks os k t ∧
    xs.length = n ∧ ∀ p ∈ xs, Within E p ∧ Walks (seeReset s) (seeReset p.pre) ∧ ∃ op align,
      plan p.pre.regs._PC = some (op,align) ∧ Retired E P p op align

variable {plan : AccessPlan} {E : Env} {P : VA → Prop} {n m : Nat} {a b c : State}

theorem Log.append (left : Log plan E P n a b) (right : Log plan E P m b c) :
    Log plan E P (n + m) a c := by
  refine ⟨left.run.append right.run, ?_⟩
  intro main k
  obtain ⟨xs, _, _, path, len, first⟩ := left.visits main k
  obtain ⟨ys, _, _, next, size, last⟩ := right.visits main k
  obtain ⟨ks, os, join⟩ := Table.concat path next
  refine ⟨xs ++ ys, ks, os, join, by rw [List.length_append, len, size], ?_⟩
  intro p mem
  rcases List.mem_append.mp mem with h | h
  · exact first p h
  · obtain ⟨inside, walk, row⟩ := last p h
    exact ⟨inside, left.run.walk.trans walk, row⟩


def Contract (plan : AccessPlan) (E : Env) (scope : VA → Prop)
    (n : Nat) (pc next : VA) (P Q : State → Prop) : Prop :=
  ∀ s, At E pc s → P s → ∃ t, Log plan E scope n s t ∧ At E next t ∧ Q t

namespace Contract
variable {scope : VA → Prop} {pc mid next : VA} {X M Y : State → Prop}

theorem ofScalar (h : RecordedContractN plan E scope n pc next X Y) :
    Contract plan E scope n pc next X Y := by
  intro s start pre
  obtain ⟨t,run,stop,out,log⟩ := h s start pre
  exact ⟨t,⟨.ofScalar run,log.visits⟩,stop,out⟩

theorem seq (left : Contract plan E scope n pc mid X M)
    (right : Contract plan E scope m mid next M Y) :
    Contract plan E scope (n+m) pc next X Y := by
  intro s start pre
  obtain ⟨u,first,atU,h⟩ := left s start pre
  obtain ⟨t,last,atT,out⟩ := right u atU h
  exact ⟨t,first.append last,atT,out⟩

/-- Index k means k+1 iterations remain, including the final fall-through. -/
theorem dowhile (inv : Nat → State → Prop) (k D : Nat)
    (back : ∀ i < k, Contract plan E scope D pc pc (inv (i+1)) (inv i))
    (last : Contract plan E scope D pc next (inv 0) Y) :
    Contract plan E scope ((k+1)*D) pc next (inv k) Y := by
  induction k with
  | zero => simpa using last
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact (back k (Nat.lt_succ_self _)).seq (ih fun i hi => back i (Nat.lt_succ_of_lt hi))

/-- The bypass owes no invariant and executes no loop body. The entering arm
carries the complete state predicate at every back edge. -/
theorem guarded {skipCost entryCost : Nat} (inv : Nat → State → Prop) (N D : Nat)
    (skip : N = 0 → Contract plan E scope skipCost pc next X Y)
    (init : N ≠ 0 → Contract plan E scope entryCost pc mid X (inv (N-1)))
    (back : ∀ k, k+1 < N → Contract plan E scope D mid mid (inv (k+1)) (inv k))
    (last : N ≠ 0 → Contract plan E scope D mid next (inv 0) Y) :
    Contract plan E scope (if N = 0 then skipCost else entryCost + N*D) pc next X Y := by
  cases N with
  | zero => exact skip rfl
  | succ n =>
    have pos := Nat.succ_ne_zero n
    rw [ite_eq_right pos]
    exact (init pos).seq (dowhile inv n D (fun k hk => back k (Nat.succ_lt_succ hk)) (last pos))


end Contract

variable {scope : VA → Prop} {pc nextPC : VA} {op : Listing.Op} {align : Nat}

theorem one {X Y : State → Prop} (placed : plan pc = some (op,align))
    (det : CodeDet E.code) (code : E.code pc op.encode)
    (step : Simd.Timed 1 E pc nextPC X Y)
    (row : ∀ p : RunStep, X p.pre → Y p.post → E.code p.pre.regs._PC op.encode →
      Cursor E.code p.pre p.pre.regs._PC op.encode → Retired E scope p op align) :
    Contract plan E scope 1 pc nextPC X Y := by
  intro s start pre
  obtain ⟨t,_,run,stop,out⟩ := step s start pre
  refine ⟨t,⟨run,?_⟩,stop,out⟩
  obtain ⟨atPC,w,mem,cur⟩ := start
  have eq := det pc w op.encode mem code
  subst w
  intro main k
  obtain ⟨xs,ks,os,path,len,each⟩ := run.path main k
  cases xs with
  | nil => cases len
  | cons p tail =>
    have nil : tail = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
    subst tail
    refine ⟨_,_,_,path,rfl,?_⟩
    intro q h
    cases List.mem_singleton.mp h
    have before : p.pre = s := by cases path with | cons pos _ _ => exact pos
    have after : p.post = t := by
      cases path with
      | cons _ _ rest => cases rest; rfl
    refine ⟨each p h,by rw [before]; exact .refl _,op,align,?_,?_⟩
    · rw [before,atPC,placed]
    · apply row
      · rwa [before]
      · rwa [after]
      · rwa [before,atPC]
      · rwa [before,atPC]

theorem noData {X Y : State → Prop} (placed : plan pc = some (op,align))
    (det : CodeDet E.code) (code : E.code pc op.encode) (hw : Continues op.encode)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true) (sh : shape op = .noData)
    (step : Simd.Timed 1 E pc nextPC X Y) : Contract plan E scope 1 pc nextPC X Y :=
  one placed det code step fun _ _ _ mem cur => ⟨mem,cur,hw.ne,RetrySafe.of_word nr,by rw [sh]; trivial⟩

variable {s : State} {x z : Simd.Snap} {rn : BitVec 5} {b : VA}

theorem recordIndexed {ix : Option AccessIndex} {off : VA} {size : Nat} (placed : plan pc = some (op,align)) (det : CodeDet E.code)
    (code : E.code pc op.encode) (hw : Continues op.encode)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true)
    {wr : Bool} (sh : shape op = .memory ⟨rn,off,size,wr,ix⟩)
    (addr : ByteAccess.indexedEffective x.core rn off ix = b) (stack : stackOK x.core.sp rn)
    (positive : 0 < align) (span : SpanAt scope b size align)
    (perm : if wr then WriteNormalOK E s b size else
      z.core.V = x.core.V ∧ ∃ d, ReadOK s x.core.V b size d)
    (step : Simd.Timed 1 E pc nextPC (Simd.atSnap s x) (Simd.atSnap s z)) :
    Contract plan E scope 1 pc nextPC (Simd.atSnap s x) (Simd.atSnap s z) := by
  refine one placed det code step ?_
  intro p input output mem cur
  have pre := input.1
  have post := output.1
  refine ⟨mem,cur,hw.ne,RetrySafe.of_word nr,?_⟩
  rw [sh]
  change Entry.Access.Valid E scope p ⟨rn,off,size,wr,ix⟩ align
  have eq : Entry.Access.addr ⟨rn,off,size,wr,ix⟩ p.pre = b := by
    unfold Entry.Access.addr
    rw [pre.2.1, pre.2.2.1]
    exact addr
  refine ⟨by change stackOK p.pre.regs.SP_EL0 rn; rw [pre.2.2.1]; exact stack,positive,?_,?_⟩
  · rw [eq]
    exact span
  · rw [eq]
    cases wr with
    | true => exact WriteNormalOK.atReached perm pre
    | false =>
      change z.core.V = x.core.V ∧ ∃ d, ReadOK s x.core.V b size d at perm
      obtain ⟨same,d,rd⟩ := perm
      unfold atSnap at post
      rw [same] at post
      exact readOfSnapshots span pre post rd

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
