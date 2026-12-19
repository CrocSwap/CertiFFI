/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SystemTableDefs
public import CertiFFI.Card.Execution.Release.Export.CheckedTable
public import CertiFFI.Card.Execution.Release.Export.SysCensusRest

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry CertiFFI.Card.Execution.Memory.Lanes
open CertiFFI.Card.Execution.Release.Export.SysCensusRest
namespace CertiFFI.Card.Execution.Release.Export.SystemCases
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem residualOther_split : ∀ f ∈ residualOther,
    f ∈ systemCensusCandidates ∨ f ∈ systemUserSys ∨ f ∈ systemSys ∨ f ∈ systemSupervisor ∨
      f ∈ systemTimedWait := by
  decide +kernel

theorem systemTable_lengths : systemCensusCandidates.length = 25 ∧ systemUserSys.length = 7 ∧
    systemSys.length = 6 ∧ systemSupervisor.length = 1 ∧ systemTimedWait.length = 2 := by
  decide +kernel

/-- The census call condition (first conjunct of `CensusFaultForm`) for the 25 candidates. -/
theorem systemCensusCandidates_calls : ∀ f ∈ systemCensusCandidates, ∀ w : FormWitness f,
    fullInventory f = some w → ∀ k ∈ w.effects.calls, k ∉ [CallKind.sys, .userSys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap] := by
  have h : ∀ f ∈ systemCensusCandidates, ((fullInventory f).map fun w => w.effects.calls.all fun
      k =>
      !([CallKind.sys, .userSys, .sysInstr128, .timedWait, .callSupervisor,
          .checkSupervisorTrap].contains k)) =
      some true := by
    decide +kernel
  intro f hf w hw k hk bad
  have e := h f hf
  rw [hw] at e
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true] at e
  have := e k hk
  simp_all

theorem systemUserSys_calls : ∀ f ∈ systemUserSys, ∀ w : FormWitness f,
    fullInventory f = some w → CallKind.userSys ∈ w.effects.calls := by
  have h : ∀ f ∈ systemUserSys, ((fullInventory f).map fun w => w.effects.calls.contains
      .userSys) = some true := by
    decide +kernel
  intro f hf w hw
  have e := h f hf
  rw [hw] at e
  simpa using e

theorem systemSys_calls : ∀ f ∈ systemSys, ∀ w : FormWitness f,
    fullInventory f = some w → CallKind.sys ∈ w.effects.calls := by
  have h : ∀ f ∈ systemSys, ((fullInventory f).map fun w => w.effects.calls.contains .sys) = some
      true := by
    decide +kernel
  intro f hf w hw
  have e := h f hf
  rw [hw] at e
  simpa using e

theorem systemSupervisor_calls : ∀ f ∈ systemSupervisor, ∀ w : FormWitness f,
    fullInventory f = some w → CallKind.callSupervisor ∈ w.effects.calls := by
  have h : ∀ f ∈ systemSupervisor, ((fullInventory f).map fun w => w.effects.calls.contains
      .callSupervisor) =
      some true := by
    decide +kernel
  intro f hf w hw
  have e := h f hf
  rw [hw] at e
  simpa using e

theorem systemTimedWait_calls : ∀ f ∈ systemTimedWait, ∀ w : FormWitness f,
    fullInventory f = some w → CallKind.timedWait ∈ w.effects.calls := by
  have h : ∀ f ∈ systemTimedWait, ((fullInventory f).map fun w => w.effects.calls.contains
      .timedWait) =
      some true := by
    decide +kernel
  intro f hf w hw
  have e := h f hf
  rw [hw] at e
  simpa using e

end CertiFFI.Card.Execution.Release.Export.SystemCases
