/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.FiniteView
public import CertiFFI.Card.Walk.Region
public import CertiFFI.Card.Interrupt.Step
import IsaWitness.Release.Export.TwoRunSeeReset

/-! Replay makes the finite projection deterministic on uninterrupted
first-return paths. No step counts are needed in the lane contracts. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.FirstReturn.Replay
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
open IsaWitness.Release.Export.TwoRunSeeReset
open Region (Env Within)
set_option autoImplicit false

abbrev View := UserRegs × (VA → Option (BitVec 8))

def project (P : VA → Prop) (k : LinuxK) (s : State) : View :=
  open Classical in
  (userRegs s, fun v => if TagClosed P v then content k s v else none)

variable {P : VA → Prop} {Config : LinuxK → State → Prop} {k : LinuxK}
  {p q : RunStep} {E : Env} {s t : State} {main : Nat} {a b d : View}

theorem clean (w : Within E p) : NoResidual.AtFetch p.pre := by
  obtain ⟨_,cur,_⟩ := w.2.2.2
  obtain ⟨c,acc,_,start⟩ := cur.ready.start
  refine ⟨c,acc,?_,(ifetchAcc_seeReset p.pre).symm.trans start.H.hacc,start.H.noResidual⟩
  apply (cfgAt_seeReset p.pre p.pre.regs._PC).symm.trans
  cases start.H.tr with
  | mapped h _ _ => exact h.cfg
  | fault _ _ h _ _ => exact h.cfg

theorem simulate (f : Form P Config k p) (cp : Config k p.pre)
    (cq : Config k q.pre) (edge : cycleEdge main k q .user k)
    (ok : q.pre = p.pre ∨ NoResidual.AtFetch q.pre)
    (eq : project P k p.pre = project P k q.pre) :
    project P k p.post = project P k q.post ∧ Config k q.post := by
  obtain ⟨_,_,_,_,_,cycle,el,el'⟩ := edge
  have init : Start P k p k q.pre := by
    refine ⟨congrArg Prod.fst eq,fun v hv => Or.inl ?_⟩
    have h := congrFun (congrArg Prod.snd eq) v
    simpa only [project,ite_eq_left hv] using h.symm
  have out := (f cp k q.pre cq ok init el).2 q.post cycle
  unfold Outcome at out
  rw [ite_eq_left el'] at out
  refine ⟨Prod.ext out.1.regs (funext fun v => ?_),out.2⟩
  by_cases hv : TagClosed P v
  · simpa only [project,ite_eq_left hv] using out.1.bytes v hv
  · simp only [project,ite_eq_right hv]

def Edge (E : Env) (main : Nat) (P : VA → Prop) (Config : LinuxK → State → Prop)
    (k : LinuxK) (a b : View) : Prop :=
  ∃ p, cycleEdge main k p .user k ∧ Within E p ∧ Config k p.pre ∧ Form P Config k p ∧
    project P k p.pre = a ∧ project P k p.post = b

theorem det (x : Edge E main P Config k a b) (y : Edge E main P Config k a d) : b = d := by
  obtain ⟨p,_,_,cp,f,rfl,rfl⟩ := x
  obtain ⟨q,edge,w,cq,_,eq,rfl⟩ := y
  exact (simulate f cp cq edge (.inr (clean w)) eq.symm).1

variable {xs : List RunStep} {ks : List LinuxK} {os : List OSWitness.Standard.V1ProcessFrame.Source} {l : LinuxK}

theorem stopped (path : PathOf (cycleEdge main) k s xs ks os l t)
    (ret : t.regs._PC = E.ret) (el : s.regs.PSTATE.EL = 0#2) (init : Config k s)
    (each : ∀ p ∈ xs, Within E p)
    (forms : ∀ p ∈ xs, cycleEdge main k p .user k → Form P Config k p) :
    Stops (Edge E main P Config k) (project P k s) (xs.map fun p => project P k p.pre) := by
  induction path with
  | nil =>
    apply Stops.done
    rintro _ ⟨p,edge,w,_,_,eq,_⟩
    have pc := congrArg (fun x : View => x.1.pc) eq
    have pre := edge.2.2.2.2.2.2.1
    simp only [project,userRegs,IsaWitness.Std.UserView.projRegs,el,pre,BEq.rfl,ite_true] at pc
    exact w.1 (pc.trans ret)
  | cons pre edge _ ih =>
    cases pre
    obtain ⟨rfl,_,_,_,rfl,_⟩ := show cycleEdge _ _ _ _ _ from edge
    have f := forms _ List.mem_cons_self edge
    have next := (simulate f init init edge (.inl rfl) rfl).2
    exact .cons ⟨_,edge,each _ List.mem_cons_self,init,f,rfl,rfl⟩
      (ih ret edge.2.2.2.2.2.2.2 next
        (fun p hp => each p (List.mem_cons_of_mem _ hp))
        (fun p hp => forms p (List.mem_cons_of_mem _ hp)))

/-- Keep the exponent symbolic. The kernel refuses to normalize powers
with a literal exponent larger than a 32-bit integer. -/
def addresses : Nat := Classical.choose (show ∃ n : Nat, n = 2^64 from ⟨_,rfl⟩)

theorem addresses_eq : addresses = 2^64 :=
  Classical.choose_spec (show ∃ n : Nat, n = 2^64 from ⟨_,rfl⟩)

/-- All user register values times all logical byte maps. Each virtual
address can hold a byte or be absent. -/
def limit : Nat := 2^6473 * 257^addresses

set_option exponentiation.threshold 6500 in
theorem cover : Covered View limit := Covered.regs.pair (Covered.memory addresses_eq)

set_option exponentiation.threshold 6500 in
theorem limit_eq : limit = 2^6473 * 257^(2^64 : Nat) :=
  by unfold limit; rw [addresses_eq]

/-- The same bound works for every program, scope, launch and initial state.
It is a cardinality bound, not a performance estimate. -/
theorem uniform :
    ∀ {E : Env} {main : Nat} {P : VA → Prop} {Config : LinuxK → State → Prop}
      {k l : LinuxK} {s t : State} {xs ks os},
      PathOf (cycleEdge main) k s xs ks os l t →
      t.regs._PC = E.ret → s.regs.PSTATE.EL = 0#2 → Config k s →
      (∀ p ∈ xs, Within E p) →
      (∀ p ∈ xs, cycleEdge main k p .user k → Form P Config k p) → xs.length ≤ limit := by
  have h := cover.limit
  intro E main P Config k l s t xs ks os path ret el init each forms
  have nd := Stops.nodup (R := Edge E main P Config k) det (stopped path ret el init each forms)
  have le := h _ nd
  rw [List.length_map] at le
  exact le

theorem runBound {n : Nat} (main : Nat) (run : Region.Run E n s t)
    (ret : t.regs._PC = E.ret) (el : s.regs.PSTATE.EL = 0#2) (init : Config k s)
    (forms : ∀ xs ks os u, PathOf (cycleEdge main) k s xs ks os k u →
      (∀ p ∈ xs, Within E p) → ∀ p ∈ xs, cycleEdge main k p .user k → Form P Config k p) :
    n ≤ limit := by
  obtain ⟨xs,ks,os,path,len,each⟩ := run.path main k
  rw [← len]
  exact uniform path ret el init each (forms xs ks os t path each)

end CertiFFI.Card.Walk.FirstReturn.Replay
end
