/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Agreement
public import CertiFFI.Card.Interrupt.ShortReads

/-! Per-call inventory of hidden control reads for the Y2 predicate.
The template is captured once at entry. Only the listed locations are compared.
The MPAM registers are not among them: they only label an access, and may differ between cores.
`SCTLR_EL1` and `TCR_EL1` are not among them either: a kernel at EL2 controls EL0 with `SCTLR_EL2` and
`TCR_EL2`, and the two can hold a virtual machine's values. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false
set_option maxRecDepth 20000

def templateFields : List Loc :=
  [.field .FeatureImpl, .field .TSTATE, .bBool .SPESampleInFlight,
   .bBitVec_8 .SPESampleSubclass, .bBitVec_64 .SPESampleEvents, .bBitVec_64 .MDCCSR_EL0] ++
  [.SCR_EL3,.HCR_EL2,.SCTLR_EL2,.HCRX_EL2,.GCSCRE0_EL1,.GCSPR_EL0,.TCR_EL2].map Loc.bBitVec_64

/-- The prefix overwrites the debug pipe bit and copies bits 30:29
from MDCCSR_EL0. Compare the EDSCR value actually used after this update. -/
def debugPipe (r : Regs) :=
  ArmFull.Functions._update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1

structure Template (entry s : State) : Prop where
  fields : Agree templateFields s.regs entry.regs
  debug : debugPipe s.regs = debugPipe entry.regs

def GuardTemplate (entry s : State) : Prop :=
  ∀ v b, UserView.el0FetchGuarded? s v = some b → UserView.fetchGuarded entry v = b

theorem guardEntry (entry : State) : GuardTemplate entry entry := by
  intro v b h
  simp [UserView.fetchGuarded,h]

theorem templateEntry (entry : State) : Template entry entry := by
  refine ⟨?_,rfl⟩
  intro x _
  exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
    (l := x) (r := entry.regs) x (List.mem_singleton_self x)

def updatedReads : List Loc :=
  [.bBool .InGuardedPage,.field .BTypeCompatible,.bBitVec_32 ._EDSCR,
    .bBitVec_8 .SPESampleSubclass,.bBitVec_64 .SPESampleEvents]

def userFields : List Loc :=
  (List.finRange 31).map Loc.gpr ++ [.field ._PC,.field .SP_EL0,.nzcv,
    .pstate .BTYPE,.pstate .DIT,.pstate .SSBS,.pstate .IL,.pstate .EL]

theorem userVisible {x : Loc} (h : x ∈ userFields) : Visible x := by
  simp only [userFields,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,
    or_false] at h
  rcases h with ⟨i,_,rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor

def Covered (reads : List Loc) : Prop :=
  ∀ x ∈ reads, x ∈ updatedReads ∨ x ∈ templateFields ∨ x ∈ userFields

theorem loadStoreCovered : Covered shortReads := by
  unfold Covered
  decide +kernel

theorem Template.control {entry s : State} {reads : List Loc} (h : Template entry s)
    (cov : Covered reads) :
    ControlAt (reads.filter fun x => decide (x ∉ updatedReads)) entry.regs s := by
  intro x hx nv
  obtain ⟨mem,kept⟩ := List.mem_filter.mp hx
  exact h.fields x (((cov x mem).resolve_left (of_decide_eq_true kept)).resolve_right
    (fun v => nv (userVisible v)))

end CertiFFI.Card.Interrupt
end
