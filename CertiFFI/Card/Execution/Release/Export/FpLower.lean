/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpSticky
public import IsaWitness.Release.Export.FpLower
public import IsaWitness.Release.Export.FpStop

/-! # User L2 (M9) FP lane iteration and effect lowering. -/

open IsaWitness.Release.Export.Access (AccessExit FpEntry FpStop TrapProjection)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open CertiFFI.Card.Execution.Proof.Faults

theorem FpStop.rangeTransfer {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog)
    (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, FpStop (k v)) → FpStop (step i a k))
    (finish : ∀ a, FpStop (next a)) : FpStop (Impl.RangeTransfer.program count step accum next) :=
  Impl.RangeTransfer.program_property FpStop count step accum next each finish

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

theorem FpStop.convert (fmt : Format) (d : Fin 32) (merge : Bool) (seed : BitVec 128)
    (v : BitVec fmt.bits) : FpStop (Convert.writeback fmt d merge seed v) := by
  unfold Convert.writeback
  split
  · exact IsaWitness.Release.Export.Access.FpStop.finish fmt d seed v
  · exact IsaWitness.Release.Export.Access.FpStop.writeV d _

theorem FpStop.merging (ctrl : Regs → BitVec 64) {k : Bool → Prog}
    (hk : ∀ b, FpStop (k b)) : FpStop (askMerging ctrl k) := by
  unfold askMerging Impl.SimdAccess.testRegs
  apply IsaWitness.Release.Export.Access.FpStop.control.test
  · apply SimdControlFacts.askFullA64 IsaWitness.Release.Export.Access.FpStop.control
    intro b
    exact IsaWitness.Release.Export.Access.FpStop.control.test (hk true) (hk false)
  · exact IsaWitness.Release.Export.Access.FpStop.control.test (hk true) (hk false)

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry]

theorem FpStop.fpLane {γ α : Type} (f : Regs → γ) (m : γ → Effects α) (hm : ∀ c, FpOnly (m c))
    {k : α → Prog} (hk : ∀ a, FpStop (k a)) : FpStop (.peek f fun c => (m c).lower k) :=
  IsaWitness.Release.Export.Access.FpStop.peek fun c => IsaWitness.Release.Export.Access.FpOnly.lower (hm c) hk

theorem FpStop.accumulate (fmt : Format) (d : Fin 32) (ctrl : BitVec 64) (src : Fin 32)
    {arith : BitVec 64 → Effects (BitVec fmt.bits)} (ha : ∀ r, FpOnly (arith r)) :
    FpStop (Forms.ScalarFP.accumulate fmt d ctrl src arith) := by
  unfold Forms.ScalarFP.accumulate
  apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.merging
  intro b
  cases b
  · apply IsaWitness.Release.Export.Access.FpStop.peek
    intro r
    exact IsaWitness.Release.Export.Access.FpOnly.lower (ha r) (IsaWitness.Release.Export.Access.FpStop.finish fmt d _)
  · apply IsaWitness.Release.Export.Access.FpStop.peek
    intro seed
    apply IsaWitness.Release.Export.Access.FpStop.peek
    intro r
    exact IsaWitness.Release.Export.Access.FpOnly.lower (ha r) (IsaWitness.Release.Export.Access.FpStop.finish fmt d seed)

variable {W : Footprint} {x : State}

omit [RestoreAlg.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry] in
theorem AccessExit.format (ft : BitVec 2) {body : Format → Prog}
    (h : ∀ fmt, AccessExit W x (body fmt)) : AccessExit W x (formatProgram ft body) := by
  unfold formatProgram
  cases Format.select ft with
  | none => exact IsaWitness.Release.Export.Access.AccessExit.undefined
  | some fmt =>
    cases fmt with
    | half => exact IsaWitness.Release.Export.Access.AccessExit.closed.test (h .half) IsaWitness.Release.Export.Access.AccessExit.undefined
    | single => exact h .single
    | double => exact h .double

theorem AccessExit.calc (tr : TrapProjection) {α : Type} (fmt : Format) (d src : Fin 32)
    (ops : Regs → α)
    {arith : α → BitVec 64 → Effects (BitVec fmt.bits)} (h : ∀ a ctrl, FpOnly (arith a ctrl)) :
    AccessExit W x (calculation fmt d src ops arith) := by
  unfold calculation
  apply IsaWitness.Release.Export.Access.AccessExit.checkFpen tr
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.of_fpStop
  apply IsaWitness.Release.Export.Access.FpStop.peek
  intro a
  apply IsaWitness.Release.Export.Access.FpStop.peek
  intro ctrl
  exact CertiFFI.Card.Execution.Release.Export.Access.FpStop.accumulate fmt d ctrl src (h a)

end CertiFFI.Card.Execution.Release.Export.Access
