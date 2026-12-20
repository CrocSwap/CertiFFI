/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Scope
public import CertiFFI.Card.Interrupt.Allowed
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
open CertiFFI.Card.Walk (Visits cycleEdge)

open CertiFFI.Card.Interrupt.Replay (Unchanged)
open KitMem (TagClosed)

/-- The write footprint misses all four instruction bytes. -/
def MissesPC (W : VA → Prop) (s : State) : Prop :=
  ∀ i < 4, ¬ TagClosed W (s.regs._PC + BitVec.ofNat 64 i)

def KeptPC (p : RunStep) : Prop :=
  ∀ i < 4, (p.pre.regs._PC + BitVec.ofNat 64 i).getLsbD 55 = false →
    userMem p.pre (p.pre.regs._PC + BitVec.ofNat 64 i) =
      userMem p.post (p.pre.regs._PC + BitVec.ofNat 64 i)

/-- A run retaining each local invariant at its actual pre-state. The
indices are local to the phase, so branch gaps require no dummy steps. -/
def Marked (C : Context) (I : Nat → State → Prop) (lo hi : Nat) (s t : State)
    (stores : List Nat := []) : Prop :=
  Visits C.main C.k (fun p => ∃ i, lo ≤ i ∧ i < hi ∧ I i p.pre ∧ KeptPC p ∧ (i ∉ stores → Unchanged p)) s t

def LocalForms (C : Context) (P : VA → Prop) (Config : LinuxK → State → Prop)
    (I : Nat → State → Prop) (lo hi : Nat) (stores : List Nat := []) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ p : RunStep, I i p.pre → KeptPC p → (i ∉ stores → Unchanged p) →
    cycleEdge C.main C.k p .user C.k →
    CertiFFI.Card.Interrupt.Form P Config C.k p

namespace Marked
variable {C : Context} {I : Nat → State → Prop} {i j l : Nat} {s t u : State}
  {W P : VA → Prop} {Config : LinuxK → State → Prop}

theorem one (run : C.Run W 1 s t) (h : I i s) (stores : List Nat := [])
    (ok : i ∈ stores ∨ W = fun _ => False := by first | exact .inr rfl | exact .inl (by decide))
    (safe : MissesPC W s := by rintro _ _ ⟨_,bad,_⟩; exact bad) :
    Marked C I i (i+1) s t stores := by
  obtain ⟨_,seg⟩ := run.steps
  obtain ⟨_,_,path⟩ := seg.path
  have len := seg.len
  apply Visits.ofPath path
  intro p hp _
  have same : p.pre = s := by
    cases path with
    | nil => cases hp
    | @cons _ _ _ _ _ q _ tail _ _ eq _ _ =>
      have nil : tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at len; omega)
      subst tail
      cases List.mem_singleton.mp hp
      exact eq
  refine ⟨i,Nat.le_refl _,Nat.lt_succ_self _,same.symm ▸ h,?_,?_⟩
  · intro j hj low
    apply Classical.byContradiction
    intro diff
    obtain ⟨left,right,eq⟩ := List.append_of_mem hp
    have hit := seg.writes left p right eq _ low diff
    rw [same] at hit
    exact safe j hj hit
  intro no v low
  apply Classical.byContradiction
  intro diff
  obtain ⟨left,right,eq⟩ := List.append_of_mem hp
  obtain ⟨_,bad,_⟩ := seg.writes left p right eq v low diff
  rw [ok.resolve_left no] at bad
  exact bad

variable {stores : List Nat}

theorem append (a : Marked C I i j s t stores) (b : Marked C I j l t u stores) (left : i ≤ j := by decide)
    (right : j ≤ l := by decide) : Marked C I i l s u stores := by
  unfold Marked at *
  refine Visits.append (a.map ?_) (b.map ?_)
  · rintro p _ ⟨n,lo,hi,h,pc,clean⟩
    exact ⟨n,lo,Nat.lt_of_lt_of_le hi right,h,pc,clean⟩
  · rintro p _ ⟨n,lo,hi,h,pc,clean⟩
    exact ⟨n,Nat.le_trans left lo,hi,h,pc,clean⟩

theorem push (a : Marked C I i j s t stores) (b : C.Run W 1 t u) (h : I j t)
    (le : i ≤ j := by decide)
    (ok : j ∈ stores ∨ W = fun _ => False := by first | exact .inr rfl | exact .inl (by decide))
    (safe : MissesPC W t := by rintro _ _ ⟨_,bad,_⟩; exact bad) : Marked C I i (j+1) s u stores :=
  a.append (one b h stores ok safe) le (Nat.le_succ _)

theorem supplied (a : Marked C I i j s t stores) (forms : LocalForms C P Config I i j stores) :
    Supplied C.main P Config C.k s t := by
  apply Visits.map a
  rintro p edge ⟨n,lo,hi,h,pc,clean⟩
  exact supplyOfForm (forms n lo hi p h pc clean edge)

end Marked

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
