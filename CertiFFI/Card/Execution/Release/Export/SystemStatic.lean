/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.VectorCycle
public import CertiFFI.Card.Execution.Release.Export.SystemTable

open IsaWitness.Release.Export.Faults (CheckedFaults)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Release.Export.SystemCases
set_option autoImplicit false

local macro "solve_system_order" : tactic =>
  `(tactic| (repeat' first
    | exact IsaWitness.Release.Export.Faults.FaultOrder.done
    | exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    | exact IsaWitness.Release.Export.Faults.FaultOrder.write
    | (refine IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine IsaWitness.Release.Export.Faults.FaultOrder.choice fun _ => ?_)
    | apply IsaWitness.Release.Export.Faults.FaultOrder.closed.test
    | apply IsaWitness.Release.Export.Faults.FaultOrder.closed.bump
    | apply IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps
    | split))

def systemStatic : List Form := [System.Clrbhb.form, System.Dgh.form, System.Psb.form,
    System.Tsb.form, System.Nop.form, System.Yield.form, System.Sev.form, System.Dmb.form,
    System.Hvc.form, System.Smc.form, System.Sb.form]

theorem checkedSystemStatic : CheckedFaults systemStatic := by
  refine
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data System.Clrbhb.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data System.Dgh.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data System.Psb.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data System.Tsb.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data System.Nop.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data System.Yield.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data System.Sev.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data System.Dmb.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data System.Hvc.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data System.Smc.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data System.Sb.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  next =>
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases (System.FeatureHints.exec .FEAT_CLRBHB none)
        System.Clrbhb.form.seeIndex [4013] ?_⟩
    intro x
    dsimp only [System.FeatureHints.exec, System.FeatureHints.completion]
    solve_system_order
  next =>
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases (System.FeatureHints.exec .FEAT_DGH none)
        System.Dgh.form.seeIndex [4015] ?_⟩
    intro x
    dsimp only [System.FeatureHints.exec, System.FeatureHints.completion]
    solve_system_order
  next =>
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases (System.FeatureHints.exec .FEAT_SPE none)
        System.Psb.form.seeIndex [4020] ?_⟩
    intro x
    dsimp only [System.FeatureHints.exec, System.FeatureHints.completion]
    solve_system_order
  next =>
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases (System.FeatureHints.exec .FEAT_TRF none)
        System.Tsb.form.seeIndex [4023] ?_⟩
    intro x
    dsimp only [System.FeatureHints.exec, System.FeatureHints.completion]
    solve_system_order
  next =>
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases System.Nop.exec System.Nop.form.seeIndex [4019] ?_⟩
    intro x
    dsimp only [System.Nop.exec]
    solve_system_order
  next =>
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases System.Yield.exec System.Yield.form.seeIndex
        [4026] ?_⟩
    intro x
    dsimp only [System.Yield.exec]
    solve_system_order
  next =>
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases System.Sev.exec System.Sev.form.seeIndex [4021] ?_⟩
    intro x
    dsimp only [System.Sev.exec]
    solve_system_order
  next =>
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases (System.callBody System.Dmb.operation)
        System.Dmb.form.seeIndex [4096, 4097] ?_⟩
    intro x
    dsimp only [System.callBody]
    solve_system_order
  next =>
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases System.Hvc.exec System.Hvc.form.seeIndex [] ?_⟩
    intro x
    dsimp only [System.Hvc.exec, System.Hvc.prog]
    solve_system_order
  next =>
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases System.Smc.exec System.Smc.form.seeIndex [] ?_⟩
    intro x
    dsimp only [System.Smc.exec, System.Smc.prog]
    solve_system_order
  next =>
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases System.Sb.exec System.Sb.form.seeIndex [] ?_⟩
    intro x
    dsimp only [System.Sb.exec, IsaWitness.Forms.Impl.FeatureProgram.wrap, System.callBody]
    solve_system_order

end CertiFFI.Card.Execution.Release.Export.SystemCases
