/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.StoreOrder

open IsaWitness.Release.Export.Faults (FaultOrder)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Lanes CertiFFI.Card.Execution.Proof.Lanes
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes.StoreOrder
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Forms.SimdStructure

def Ordered (f : Form) : Prop :=
  ∀ w : FormWitness f, fullInventory f = some w →
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x)

theorem ofData {f : Form} (d : FormData f) (eq : fullInstance.data f = some d)
    (h : ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x)) :
    Ordered f := by
  intro w hw
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
  split at hw
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans eq)
    cases Option.some.inj hw
    exact h
  · contradiction

theorem checkSt1Lane : Ordered St1Lane.form := by
  apply ofData St1Lane.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St1Lane.exec St1Lane.form.seeIndex [7, 4354] ?_
  intro x
  change FaultOrder (St1Lane.program x)
  unfold St1Lane.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact singleN _ _ _ _ _

theorem checkSt1LanePost : Ordered St1LanePost.form := by
  apply ofData St1LanePost.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St1LanePost.exec St1LanePost.form.seeIndex [4355] ?_
  intro x
  change FaultOrder (St1LanePost.program x)
  unfold St1LanePost.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact single _ _ _ _

theorem checkSt2Lane : Ordered St2Lane.form := by
  apply ofData St2Lane.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St2Lane.exec St2Lane.form.seeIndex [7, 4356] ?_
  intro x
  change FaultOrder (St2Lane.program x)
  unfold St2Lane.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact singleN _ _ _ _ _

theorem checkSt2LanePost : Ordered St2LanePost.form := by
  apply ofData St2LanePost.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St2LanePost.exec St2LanePost.form.seeIndex [4357] ?_
  intro x
  change FaultOrder (St2LanePost.program x)
  unfold St2LanePost.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact singleN _ _ _ _ _

theorem checkSt3Lane : Ordered St3Lane.form := by
  apply ofData St3Lane.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St3Lane.exec St3Lane.form.seeIndex [7, 4358] ?_
  intro x
  change FaultOrder (St3Lane.program x)
  unfold St3Lane.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact singleN _ _ _ _ _

theorem checkSt3LanePost : Ordered St3LanePost.form := by
  apply ofData St3LanePost.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St3LanePost.exec St3LanePost.form.seeIndex [4359] ?_
  intro x
  change FaultOrder (St3LanePost.program x)
  unfold St3LanePost.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact singleN _ _ _ _ _

theorem checkSt4Lane : Ordered St4Lane.form := by
  apply ofData St4Lane.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St4Lane.exec St4Lane.form.seeIndex [7, 4360] ?_
  intro x
  change FaultOrder (St4Lane.program x)
  unfold St4Lane.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact singleN _ _ _ _ _

theorem checkSt4LanePost : Ordered St4LanePost.form := by
  apply ofData St4LanePost.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St4LanePost.exec St4LanePost.form.seeIndex [4361] ?_
  intro x
  change FaultOrder (St4LanePost.program x)
  unfold St4LanePost.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact singleN _ _ _ _ _

theorem checkSt1 : Ordered St1.form := by
  apply ofData St1.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St1.exec St1.form.seeIndex [7] ?_
  intro x
  change FaultOrder (St1.program x)
  unfold St1.program multipleProg
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact mult _ _ _ _ none

theorem checkSt2 : Ordered St2.form := by
  apply ofData St2.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St2.exec St2.form.seeIndex [7] ?_
  intro x
  change FaultOrder (St2.program x)
  unfold St2.program multipleProg
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact mult _ _ _ _ none

theorem checkSt3 : Ordered St3.form := by
  apply ofData St3.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St3.exec St3.form.seeIndex [7] ?_
  intro x
  change FaultOrder (St3.program x)
  unfold St3.program multipleProg
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact mult _ _ _ _ none

theorem checkSt4 : Ordered St4.form := by
  apply ofData St4.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St4.exec St4.form.seeIndex [7] ?_
  intro x
  change FaultOrder (St4.program x)
  unfold St4.program multipleProg
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact mult _ _ _ _ none

theorem checkSt1MultiplePost : Ordered St1MultiplePost.form := by
  apply ofData St1MultiplePost.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St1MultiplePost.exec St1MultiplePost.form.seeIndex [] ?_
  intro x
  change FaultOrder (St1MultiplePost.program x)
  unfold St1MultiplePost.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact mult _ _ _ _ (some x.rm)

theorem checkSt2MultiplePost : Ordered St2MultiplePost.form := by
  apply ofData St2MultiplePost.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St2MultiplePost.exec St2MultiplePost.form.seeIndex [] ?_
  intro x
  change FaultOrder (St2MultiplePost.program x)
  unfold St2MultiplePost.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact mult _ _ _ _ (some x.rm)

theorem checkSt3MultiplePost : Ordered St3MultiplePost.form := by
  apply ofData St3MultiplePost.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St3MultiplePost.exec St3MultiplePost.form.seeIndex [] ?_
  intro x
  change FaultOrder (St3MultiplePost.program x)
  unfold St3MultiplePost.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact mult _ _ _ _ (some x.rm)

theorem checkSt4MultiplePost : Ordered St4MultiplePost.form := by
  apply ofData St4MultiplePost.data rfl
  refine IsaWitness.Release.Export.Faults.FaultOrder.cases St4MultiplePost.exec St4MultiplePost.form.seeIndex [] ?_
  intro x
  change FaultOrder (St4MultiplePost.program x)
  unfold St4MultiplePost.program
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact mult _ _ _ _ (some x.rm)

def stores := formsStructureLane.drop 4 ++ formsStructureStores

theorem checked {f : Form} (hf : f ∈ stores) : Ordered f := by
  simp only [stores, formsStructureLane, formsStructureStores, List.drop_succ_cons,
    List.drop_zero, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact checkSt1Lane
  · exact checkSt1LanePost
  · exact checkSt2Lane
  · exact checkSt2LanePost
  · exact checkSt3Lane
  · exact checkSt3LanePost
  · exact checkSt4Lane
  · exact checkSt4LanePost
  · exact checkSt1
  · exact checkSt2
  · exact checkSt3
  · exact checkSt4
  · exact checkSt1MultiplePost
  · exact checkSt2MultiplePost
  · exact checkSt3MultiplePost
  · exact checkSt4MultiplePost

end CertiFFI.Card.Execution.Memory.Lanes.StoreOrder
