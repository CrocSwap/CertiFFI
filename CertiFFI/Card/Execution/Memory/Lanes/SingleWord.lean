/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Memory.Lanes.SingleWordDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.StructureDestinations
public import CertiFFI.Card.Execution.Release.Export.SimdStructL5AP4
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Memory.Lanes (singleLoad)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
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

open IsaWitness.Cycle.Proof.User.Lanes OSWitness.Deploy.Execution.Proof.Lanes IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts


open IsaWitness.Std.SummaryPhase0
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved
open IsaWitness.Forms.Impl.Forms

theorem singleLoad_table :
    allForms.all (fun f =>
      ((f.mask &&& 0x0d400000#32) != (f.value &&& 0xbf400000#32)) ||
      decide (f ∈ formsStructureLoads)) = true := by
  decide +kernel

omit [SailReal.Laws real] in
theorem singleLoad_form (form : ExecForm real inv w x r d cs) (word : singleLoad w) :
    d.form ∈ formsStructureLoads := by
  have hm : matchesForm d.form w = true := by
    rcases form.2.2 with ⟨hd,_⟩ | ⟨_,_,_,_,_,_,_,_,hd,_⟩
    · have cl := classify_form hd
      unfold classifyForm at cl
      have yes := List.find?_some cl
      exact yes
    · have cl := classifyAbove_form hd
      unfold classifyFormAbove at cl
      have hm := List.find?_some cl
      simp only [Bool.and_eq_true] at hm
      exact hm.2
  have hv : w &&& d.form.mask = d.form.value :=
    by
      simp only [matchesForm, Bool.and_eq_true, beq_iff_eq] at hm
      exact hm.1
  have chk := List.all_eq_true.mp singleLoad_table d.form
    (IsaWitness.Cycle.Proof.AllForms.allForms_mem _)
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at chk
  rcases chk with bad | ok
  · apply False.elim
    apply bad
    unfold singleLoad at word
    rw [← word, ← hv, ← BitVec.and_assoc, BitVec.and_comm d.form.mask]
  · exact ok

theorem singleLoad_of_mask {f : Form} (enc : w &&& f.mask = f.value)
    (m : f.mask &&& 0xbf400000#32 = 0xbf400000#32)
    (v : f.value &&& 0xbf400000#32 = 0x0d400000#32) : singleLoad w := by
  rw [← enc, BitVec.and_assoc, m] at v
  exact v

end CertiFFI.Card.Execution.Memory.Lanes
