/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SystemTable
public import CertiFFI.Card.Execution.Release.Export.TimedCase

open IsaWitness.Release.Export.Faults (FaultOrder)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.System.Missing11
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults IsaWitness.Cycle.Proof.User.Syndrome CertiFFI.Card.Execution.Proof.Syndrome
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.Faults


open CertiFFI.Card.Execution.Release.Export.SystemCases
open IsaWitness.Forms.Impl.Forms.System
namespace CertiFFI.Card.Execution.Release.Export.HintOrder
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def Only : ∀ {α : Type}, State → Call α → Prop
  | _, _, .userSys (.hint _) => True
  | _, _, .exc (.branchTargetException ..) => True
  | _, _, _ => False

def Good (p : Prog) : Prop := FaultOrder p ∧ ∀ G, p.CallArgs @Only G

private theorem call (h : SystemHintOp) : Good (Hint.callP h) :=
  ⟨⟨Or.inr ⟨fun _ => trivial, fun _ => ⟨Prog.Calls.done, Prog.Raises.done⟩⟩,
    fun _ => And.intro (fun _ _ => trivial) (fun _ => trivial)⟩,
    fun _ => And.intro (fun _ _ => trivial) (fun _ => trivial)⟩

private theorem test {c : State → Bool} {p q : Prog} (h : Good p) (k : Good q) :
    Good (.test c p q) := ⟨IsaWitness.Release.Export.Faults.FaultOrder.closed.test h.1 k.1,fun _ => And.intro (h.2 _) (k.2 _)⟩

private theorem fail {e : State → exception} : Good (.raise e) :=
  ⟨IsaWitness.Release.Export.Faults.FaultOrder.fail, fun _ => trivial⟩

private theorem done : Good .done := ⟨IsaWitness.Release.Export.Faults.FaultOrder.done, fun _ => trivial⟩

private theorem eod (b : Bool) {p : Prog} (h : Good p) : Good (Impl.EodCases.eodW b p) := by
  cases b
  · exact h
  · refine ⟨IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => trivial) (fun _ => h.1)) h.1,?_⟩
    exact fun _ => And.intro (And.intro (fun _ _ => trivial) (fun _ => h.2 _)) (h.2 _)

private theorem decode (see : Int) (ks : List Nat) {p : Prog} (h : Good p) :
    Good (IsaWitness.Std.BtiStep.decodePrefix see ks p) := by
  refine ⟨IsaWitness.Release.Export.Faults.FaultOrder.decode see ks h.1,?_⟩
  suffices ∀ G, (IsaWitness.Std.BtiStep.bumps ks p).CallArgs @Only G from fun _ => this _
  induction ks with
  | nil => exact h.2
  | cons _ _ ih => exact fun _ => ih _

private theorem bti {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ y, Good (E.prog y)) : ∀ cs ∈ Impl.BtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] y, Good (cs.prog real y) := by
  intro cs hc real _ y
  simp only [Impl.BtiStep.cases,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h y)
  · exact decode see ks (eod true (h y))

private theorem eodAll {F : Type} (E : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b y, Good (E b y)) : ∀ cs ∈ Impl.EodCases.cases E see ks,
      ∀ (real : Type) [SailReal real] y, Good (cs.prog real y) := by
  intro cs hc real _ y
  simp only [Impl.EodCases.cases,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h false y)
  · exact decode see ks (h true y)

private theorem hintBody (b : Bool) (x : Hint.Fields) : Good (Hint.body b x) := by
  unfold Hint.body
  split
  · exact eod b done
  · exact eod b (call _)
  · exact test (eod b done) (eod b fail)
  · exact fail
  · exact eod b fail

private theorem fullInstance_data_eq {f : Form} (d : FormData f)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    (h : fullInstance.data f = some d) :
    fullInventory f = some (fullInstance.valid f d h).toWitness := by
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
  split
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans h)
    rfl
  · rename_i hd
    rw [h] at hd
    cases hd

theorem checked [IsaWitness.ModelIface.ModelFacts.ForArch] {f : Form} {w : FormWitness f}
    (h : f ∈ systemUserSys) (canon : fullInventory f = some w) :
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] y, Good (cs.prog real y) := by
  simp only [systemUserSys,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Chkfeat.data rfl).symm.trans canon)
    exact bti (FeatureHints.exec .FEAT_CHK (some .SystemHintOp_CHKFEAT)) Chkfeat.form.seeIndex
      [4012]
      (fun _ => test (call .SystemHintOp_CHKFEAT) fail)
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Csdb.data rfl).symm.trans canon)
    exact bti Csdb.exec Csdb.form.seeIndex [4014] (fun _ => call .SystemHintOp_CSDB)
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Esb.data rfl).symm.trans canon)
    exact bti (FeatureHints.exec .FEAT_RAS (some .SystemHintOp_ESB)) Esb.form.seeIndex [4016]
      (fun _ => test (call .SystemHintOp_ESB) fail)
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Hint.data rfl).symm.trans canon)
    exact eodAll Hint.body Hint.form.seeIndex [4018] hintBody
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Sevl.data rfl).symm.trans canon)
    exact bti Sevl.exec Sevl.form.seeIndex [4022] (fun _ => call .SystemHintOp_SEVL)
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Wfe.data rfl).symm.trans canon)
    exact bti Wfe.exec Wfe.form.seeIndex [4024] (fun _ => call .SystemHintOp_WFE)
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Wfi.data rfl).symm.trans canon)
    exact bti Wfi.exec Wfi.form.seeIndex [4025] (fun _ => call .SystemHintOp_WFI)

end CertiFFI.Card.Execution.Release.Export.HintOrder
