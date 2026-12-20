/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Scope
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

/-- A run retaining each local invariant at its actual pre-state. The
indices are local to the phase, so branch gaps require no dummy steps. -/
def Marked (C : Context) (I : Nat → State → Prop) (lo hi : Nat) (s t : State) : Prop :=
  Visits C.main C.k (fun p => ∃ i, lo ≤ i ∧ i < hi ∧ I i p.pre) s t

def LocalForms (C : Context) (P : VA → Prop) (Config : LinuxK → State → Prop)
    (I : Nat → State → Prop) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ p : RunStep, I i p.pre → cycleEdge C.main C.k p .user C.k →
    CertiFFI.Card.Interrupt.Form P Config C.k p

namespace Marked
variable {C : Context} {I : Nat → State → Prop} {i j l : Nat} {s t u : State}
  {W P : VA → Prop} {Config : LinuxK → State → Prop}

theorem one (run : C.Run W 1 s t) (h : I i s) : Marked C I i (i+1) s t := by
  obtain ⟨_,seg⟩ := run.steps
  obtain ⟨_,_,path⟩ := seg.path
  apply Visits.one path seg.len
  intro p pre _
  exact ⟨i,Nat.le_refl _,Nat.lt_succ_self _,pre.symm ▸ h⟩

theorem append (a : Marked C I i j s t) (b : Marked C I j l t u) (left : i ≤ j := by decide)
    (right : j ≤ l := by decide) : Marked C I i l s u := by
  unfold Marked at *
  refine Visits.append (a.map ?_) (b.map ?_)
  · rintro p _ ⟨n,lo,hi,h⟩
    exact ⟨n,lo,Nat.lt_of_lt_of_le hi right,h⟩
  · rintro p _ ⟨n,lo,hi,h⟩
    exact ⟨n,Nat.le_trans left lo,hi,h⟩

theorem push (a : Marked C I i j s t) (b : C.Run W 1 t u) (h : I j t)
    (le : i ≤ j := by decide) : Marked C I i (j+1) s u :=
  a.append (one b h) le (Nat.le_succ _)

theorem supplied (a : Marked C I i j s t) (forms : LocalForms C P Config I i j) :
    Supplied C.main P Config C.k s t := by
  apply Visits.map a
  rintro p edge ⟨n,lo,hi,h⟩
  exact supplyOfForm (forms n lo hi p h edge)

end Marked

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
