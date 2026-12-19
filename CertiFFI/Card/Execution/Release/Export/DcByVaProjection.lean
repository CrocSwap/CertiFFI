/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.ZvaProjection
public import CertiFFI.Card.Execution.Release.Export.Retry
import IsaWitness.Release.Export.UserReadAlignProjection
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags

public section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.ModelIface.Step.S3Zva IsaWitness.Cycle.Proof.S3V2.DcClosed
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry IsaWitness.Release.Instruction.Syndrome

namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false
set_option maxHeartbeats 800000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

private theorem reachInv : S3V2F.reachExec_execInv fullInventory :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.reachExec_execInv

private theorem kit : DcKit fullInventory := IsaWitness.Export.S3Dc.dcKit reachInv
attribute [local instance] kit

private theorem cacheTranslate {W : Footprint} {x : State} (ram : DataMemoryBacked x)
    (Iw E : State → Prop) : DcTrContract W x Iw E := by
  constructor <;> intro cr va size u hu
  all_goals
    have h := hu.1.1.1
    have user := h.1.user
    have pair := IsaWitness.ModelIface.Arch.S3DcTranslate.Facts.dcConstruct_run cr
      user.el0 user.noAArch32Above user.aa64el0 user.securityEncoding user.aarch64
      h.2.1 h.2.2.1 h.2.2.2
  · obtain ⟨⟨acc, t, run, hr, hm, ht, hel, hns, hk, hp⟩, _⟩ := pair
    have inv := kit.execInvW_same hr hm ht hu
    obtain ⟨c, scope⟩ := dcScope_of_fields_backed (canon := fullInventory)
      ram inv va acc hel hns hk hp
    refine ⟨(dcTranslateOutcome_bind (canon := fullInventory) hu size run hr hm ht scope).1, ?_⟩
    obtain ⟨ad, v, ok, _⟩ :=
      IsaWitness.ModelIface.Arch.S3DcTranslate.Facts.translateAddress_cache scope size
    simp only [Bind.bind, EStateM.bind, run, ok]
    intro _ _ bad
    cases bad
  · obtain ⟨_, ⟨acc, t, run, hr, hm, ht, hel, hns, hk, hp⟩⟩ := pair
    have inv := kit.execInvW_same hr hm ht hu
    obtain ⟨c, scope⟩ := dcScope_of_fields_backed (canon := fullInventory)
      ram inv va acc hel hns hk hp
    refine ⟨(dcTranslateOutcome_bind (canon := fullInventory) hu size run hr hm ht scope).1, ?_⟩
    obtain ⟨ad, v, ok, _⟩ :=
      IsaWitness.ModelIface.Arch.S3DcTranslate.Facts.translateAddress_cache scope size
    simp only [Bind.bind, EStateM.bind, run, ok]
    intro _ _ bad
    cases bad

theorem dcByVaStep {W : Footprint} {x : State} {Iw E : State → Prop}
    (ram : DataMemoryBacked x) (weak : ∀ v, ExecInvW W x v → Iw v)
    (trap : Trap024OK W x E)
    (abort : ∀ v, ExecInvW W x v → ∀ t, CycleEpilogueReady t → projRegs t = projRegs v → E t)
    (leaf : SysLeaf) (mem : leaf ∈ dcByVaLeaves)
    (el a : BitVec 2) (b : BitVec 3) (c : BitVec 4) (e : BitVec 3) (d : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    Ps W x Iw E (leaf el a b c e d t) := by
  intro u hu
  refine IsaWitness.ModelIface.Step.Export.S3DcVa.facts.dcByVa_leaves weak ?_
    (fun v target hv route => trap v target 24 hv (.inr rfl) route)
    (cacheTranslate ram Iw E) leaf mem el a b c e d t ht u hu
  intro v va fault before hv shape data regs _ _
  obtain ⟨final, run, ep, eq⟩ :=
    abort_projection_terminal hv.1.1 data before regs va fault before shape rfl rfl
  exact ⟨final, run, abort v hv final ep eq⟩

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
