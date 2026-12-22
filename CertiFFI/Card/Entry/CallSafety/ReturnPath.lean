/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Return
public import CertiFFI.Card.Entry.FunctionalAdapter
public import CertiFFI.Card.Entry.ReachedAccess

/-! Run each nested proof at its own entry. Restore the original walk
anchor on exit. A record excluding the continuation gives a first-hit
guarantee for every shorter execution from the same state. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Return
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop}
  {pc target finish : VA} {s₀ u v z dst : State} {t out : StateSnap} {k n : Nat}

theorem Entered.localPrefix (h : Entered plan E scope pc target s₀ t u v) :
    Prefix E 0 target v (link pc t) v :=
  Prefix.start h.cursor (atState.localAnchor h.snap)

theorem Entered.restore (h : Entered plan E scope pc target s₀ t u v)
    (snap : atSnap v out z) : atSnap s₀ out z :=
  ⟨h.snap.1.trans snap.1,snap.2⟩

theorem Entered.liftPrefix (h : Entered plan E scope pc target s₀ t u v)
    (p : Prefix E k pc s₀ t u) (localRun : Prefix E n finish v out z) :
    Prefix E (k+1+n) finish s₀ out z :=
  ⟨(h.prefix p).run.append localRun.run,localRun.cursor,h.restore localRun.snap⟩

theorem Body.ofLocal {Q : State → StateSnap → Prop}
    (child : ∀ v, Entered plan E scope pc target s₀ t u v →
      RecordedContractN plan E scope n target finish
        (fun x => x = v) (holds v (Q v))) :
    Body plan E scope n pc target finish s₀ t u Q := by
  intro src h s atS eq
  obtain ⟨d,run,stop,⟨w,post,snap⟩,log⟩ := child src h s atS eq
  exact ⟨d,run,stop,⟨w,post,h.restore snap⟩,log⟩

section Paths
variable {a b c : LinuxK} {xs ys : List RunStep} {ks ls : List LinuxK}
  {os ps : List OSWitness.Standard.V1ProcessFrame.Source}

private theorem postEq {p q : RunStep} {o r} {i j : LinuxK}
    (x : cycleEdge 0 a p o i) (y : cycleEdge 0 b q r j) (eq : p.pre = q.pre) :
    p.post = q.post := by
  have first := x.2.2.2.2.2.1
  have second := y.2.2.2.2.2.1
  rw [eq] at first
  unfold SailCycleV42 at first second
  injection first.symm.trans second

private theorem comparePaths (x : PathOf (cycleEdge 0) a s₀ xs ks os b u)
    (y : PathOf (cycleEdge 0) a s₀ ys ls ps c v) :
    (xs.length = ys.length → u = v) ∧
    (xs.length < ys.length → ∃ p ∈ ys, p.pre = u) := by
  induction x generalizing ys ls ps with
  | nil =>
    cases y with
    | nil => exact ⟨fun _ => rfl,fun h => False.elim ((Nat.lt_irrefl _) h)⟩
    | cons pre _ _ => exact ⟨by simp,fun _ => ⟨_,List.mem_cons_self ..,pre⟩⟩
  | cons pre edge _ ih =>
    cases y with
    | nil => simp
    | cons eq next tail =>
      cases edge.2.2.2.2.1
      cases next.2.2.2.2.1
      rw [← postEq edge next (pre.trans eq.symm)] at tail
      obtain ⟨same,earlier⟩ := ih tail
      refine ⟨fun h => same (Nat.succ.inj h),?_⟩
      intro h
      obtain ⟨p,mem,e⟩ := earlier (Nat.lt_of_succ_lt_succ h)
      exact ⟨p,List.mem_cons_of_mem _ mem,e⟩

end Paths

theorem Prefix.unique (p : Prefix E k pc s₀ t u) (kernel : LinuxK)
    (other : SysRun E k s₀ v) : u = v := by
  obtain ⟨_,_,_,x,l,_⟩ := p.run.path 0 kernel
  obtain ⟨_,_,_,y,m,_⟩ := other.path 0 kernel
  exact (comparePaths x y).1 (l.trans m.symm)

/-- Include the execution witness even when used independently
of the surrounding call record. -/
structure FirstHit (E : Env) (n : Nat) (target : VA) (u dst : State) : Prop where
  run : SysRun E n u dst
  stop : dst.regs._PC = target
  earlier : ∀ j < n, ∀ s, SysRun E j u s → s.regs._PC ≠ target

theorem firstHit (kernel : LinuxK)
    (log : Recorded (omitPC plan target) E scope n u dst)
    (stop : dst.regs._PC = target) : FirstHit E n target u dst := by
  refine ⟨log.run,stop,?_⟩
  intro j lt s prior hit
  obtain ⟨_,_,_,x,l,_⟩ := prior.path 0 kernel
  obtain ⟨_,_,_,y,m,each⟩ := log.visits 0 kernel
  obtain ⟨p,mem,pre⟩ := (comparePaths x y).2 (by omega)
  obtain ⟨_,_,_,_,placed,_⟩ := each p mem
  simp [omitPC,pre,hit] at placed

/-- The call itself is always before the continuation. Masking the
continuation on the RET row also needs checked placement separation. -/
theorem CallRow.omitResume (h : CallRow plan E pc target) :
    CallRow (omitPC plan (pc+4#64)) E pc target := by
  obtain ⟨w,imm,d,site,row⟩ := h
  refine ⟨w,imm,d,site,?_⟩
  have ne : pc ≠ pc + 4#64 := by bv_omega
  simpa [omitPC,ne] using row

theorem RetRow.omit (h : RetRow plan E finish) (ne : finish ≠ target) :
    RetRow (omitPC plan target) E finish := by
  obtain ⟨d,row⟩ := h.placed
  exact ⟨h.code,d,by simpa [omitPC,ne] using row⟩

theorem Resumed.first (h : Resumed (omitPC plan (pc+4#64)) E scope k n pc s₀ u out dst)
    (kernel : LinuxK) :
    FirstHit E n (pc+4#64) u dst ∧ Resumed plan E scope k n pc s₀ u out dst := by
  refine ⟨firstHit kernel h.log h.next.cursor.1,h.next,h.run,h.log.extend ?_⟩
  intro addr row found
  unfold omitPC at found
  split at found
  · contradiction
  exact found

end CertiFFI.Card.Entry.CallSafety.Return
end
