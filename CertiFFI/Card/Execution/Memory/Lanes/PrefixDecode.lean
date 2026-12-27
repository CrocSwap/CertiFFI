/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.PrefixControl
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (set_census)
@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts

open IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
namespace Prefix
variable {ts : List (Fin 32)}

theorem decode {p : Prog} (see : Int) (ks : List Nat) (h : Prefix ts p) :
    Prefix ts (Impl.BtiStep.decodePrefix see ks p) := by
  intro W x back mem hd calls sets frames safe G args s hg hi e u err
  cases sets with | setRegs sub sk =>
    cases frames with | setRegs fr fk =>
      rw [Impl.BtiStep.decodePrefix, run_setRegs_l2] at err
      apply Or.imp_right (Traced.lift ReadPath.write)
      exact (closed ts).bumps ks h back mem hd calls sk fk safe _ args _
        ⟨s,hg,rfl⟩ (set_census hd _ _ sub (by decide +kernel) fr s hi) e u err

theorem bti {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (enc : F → BitVec 32) (h : ∀ x, Prefix (structureTargets (enc x)) (E.prog x)) :
    ∀ cs ∈ Impl.BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] x,
      Prefix (structureTargets (enc x)) (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h x)
  · apply decode
    apply (closed _).test
    · apply call
      · intro s; simp [Call.kind, Exc.kind, simpleKinds]
      · exact fun _ h => h
      · exact fun _ => trivial
      · exact fun _ => h x
    · exact h x

def Checked {f : Form} (d : FormData f) : Prop :=
  ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x,
    Prefix (structureTargets (d.encode x)) (cs.prog real x)

def CheckedForm (f : Form) : Prop :=
  ∀ w : FormWitness f, fullInventory f = some w →
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x,
      Prefix (structureTargets (w.spec.encode x)) (cs.prog real x)

theorem ofData {f : Form} (d : FormData f) (eq : fullInstance.data f = some d)
    (h : Checked d) : CheckedForm f := by
  intro w hw
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
  split at hw
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans eq)
    cases Option.some.inj hw
    exact h
  · contradiction

end Prefix
end CertiFFI.Card.Execution.Memory.Lanes
