/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Defs.CensusCallKinds
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.ErrorCallsDefs
public import CertiFFI.Card.Execution.Proof.Faults.SimpleErrorCalls
public import IsaWitness.Cycle.Export.UserFaultOrder

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `SysErrorCalls` — PAC/profile/dsb/undef/debug call families (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Faults
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

theorem censusErrorCalls {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {r : State} {term : ∀ {α : Type}, Call α → Prop}
    (hSimple : ErrorCalls @Q E W simpleErrorKinds r @term)
    (hMem : ErrorCalls @Q E W memCallKinds r @term)
    (hAux : ErrorCalls @Q E W auxCensusCallKinds r @term) :
    ErrorCalls @Q E W censusCallKinds r @term :=
  fun a u hm hi hq => ErrorCalls.append (ErrorCalls.append hSimple hMem) hAux a u hm hi hq

theorem auxCensusCallKinds_not_excluded :
    ∀ k ∈ auxCensusCallKinds, k ∉ censusExcludedCalls := by
  intro k hk hbad
  simp only [auxCensusCallKinds, censusExcludedCalls, List.mem_cons, List.not_mem_nil,
    or_false] at hk hbad
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hbad

end CertiFFI.Card.Execution.Proof.Faults
