/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpStop

/-! # User L2 (M9) FP lane iteration and effect lowering. -/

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

theorem FpStop.peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, FpStop (k v)) : FpStop (.peek f k) := by
  intro x s hs e t hr
  rw [run_peek_l2] at hr
  exact h _ hs hr

theorem FpStop.setDone {g : State → Regs → Regs} {fp : Footprint} :
    FpStop (.setRegs g fp .done) := by
  intro x s _ e t hr
  rw [run_setRegs_l2] at hr
  cases hr

theorem FpStop.rangeTransfer {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog)
    (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, FpStop (k v)) → FpStop (step i a k))
    (finish : ∀ a, FpStop (next a)) : FpStop (Impl.RangeTransfer.program count step accum next) :=
  Impl.RangeTransfer.program_property FpStop count step accum next each finish

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

theorem FpStop.writeV {n : Nat} (i : Fin 32) (v : Regs → BitVec n) :
    FpStop (Impl.SimdReg.writeV i v) := by
  open FpStop in
    exact control.test
      (lengthSetup control true (askEnabled control fun _ => choose (by trivial) fun _ => setDone))
      (lengthSetup control false (askEnabled control fun _ => choose (by trivial) fun _ => setDone))

theorem FpStop.finish (fmt : Format) (dst : Fin 32) (seed : BitVec 128) (v : BitVec fmt.bits) :
    FpStop (Forms.ScalarFP.finish fmt dst seed v) := FpStop.writeV _ _

theorem FpStop.convert (fmt : Format) (d : Fin 32) (merge : Bool) (seed : BitVec 128)
    (v : BitVec fmt.bits) : FpStop (Convert.writeback fmt d merge seed v) := by
  unfold Convert.writeback
  split
  · exact FpStop.finish fmt d seed v
  · exact FpStop.writeV d _

theorem FpStop.merging (ctrl : Regs → BitVec 64) {k : Bool → Prog}
    (hk : ∀ b, FpStop (k b)) : FpStop (askMerging ctrl k) := by
  unfold askMerging Impl.SimdAccess.testRegs
  apply FpStop.control.test
  · apply SimdControlFacts.askFullA64 FpStop.control
    intro b
    exact FpStop.control.test (hk true) (hk false)
  · exact FpStop.control.test (hk true) (hk false)

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry]
theorem FpOnly.lower {α : Type} {m : Effects α} (hm : FpOnly m)
    {k : α → Prog} (hk : ∀ a, FpStop (k a)) : FpStop (m.lower k) := by
  induction m <;> simp only [FpOnly] at hm <;> rw [Effects.lower]
  case pure a => exact hk a
  case alternate next ih => exact FpStop.peek (fun v => ih v (hm v))
  case query q next ih =>
    have tail : ∀ v, FpStop ((next v).lower k) := fun v => ih v (hm v)
    cases q with
    | aarch32 => rw [ControlQuery.lower]; intro x s; exact tail false
    | streaming => rw [ControlQuery.lower]; intro x s; exact FpStop.peek tail
    | fullA64 => rw [ControlQuery.lower]; intro x s; exact askFullA64 FpStop.control tail
  case ufc next ih => exact FpStop.write setUfc_frames projRegsFP_setUfc (ih hm)
  case tinyRound b next ih =>
    split
    · exact FpStop.write setUfc_frames projRegsFP_setUfc (ih hm)
    · exact ih hm
  case bump site next ih => exact FpStop.control.bump (ih hm)
  case choose site gen pureDraw recorded next ih =>
    intro x s hs e t hr
    obtain ⟨v, hv⟩ := pureDraw (nextLabel site s) (bumpState site s)
    rw [run_choose_l2, EStateM.bind, hv] at hr
    exact ih v (hm v) (s := bumpState site s) (FpStop.bumped site hs) hr
  case fpException e fpcr next ih => exact FpStop.process e fpcr (ih hm)

theorem FpStop.fpLane {γ α : Type} (f : Regs → γ) (m : γ → Effects α) (hm : ∀ c, FpOnly (m c))
    {k : α → Prog} (hk : ∀ a, FpStop (k a)) : FpStop (.peek f fun c => (m c).lower k) :=
  FpStop.peek fun c => FpOnly.lower (hm c) hk

theorem FpStop.accumulate (fmt : Format) (d : Fin 32) (ctrl : BitVec 64) (src : Fin 32)
    {arith : BitVec 64 → Effects (BitVec fmt.bits)} (ha : ∀ r, FpOnly (arith r)) :
    FpStop (Forms.ScalarFP.accumulate fmt d ctrl src arith) := by
  unfold Forms.ScalarFP.accumulate
  apply FpStop.merging
  intro b
  cases b
  · apply FpStop.peek
    intro r
    exact FpOnly.lower (ha r) (FpStop.finish fmt d _)
  · apply FpStop.peek
    intro seed
    apply FpStop.peek
    intro r
    exact FpOnly.lower (ha r) (FpStop.finish fmt d seed)

variable {W : Footprint} {x : State}

omit [RestoreAlg.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry] in
theorem AccessExit.format (ft : BitVec 2) {body : Format → Prog}
    (h : ∀ fmt, AccessExit W x (body fmt)) : AccessExit W x (formatProgram ft body) := by
  unfold formatProgram
  cases Format.select ft with
  | none => exact AccessExit.undefined
  | some fmt =>
    cases fmt with
    | half => exact AccessExit.closed.test (h .half) AccessExit.undefined
    | single => exact h .single
    | double => exact h .double

theorem AccessExit.calc (tr : TrapProjection) {α : Type} (fmt : Format) (d src : Fin 32)
    (ops : Regs → α)
    {arith : α → BitVec 64 → Effects (BitVec fmt.bits)} (h : ∀ a ctrl, FpOnly (arith a ctrl)) :
    AccessExit W x (calculation fmt d src ops arith) := by
  unfold calculation
  apply AccessExit.checkFpen tr
  apply AccessExit.of_fpStop
  apply FpStop.peek
  intro a
  apply FpStop.peek
  intro ctrl
  exact FpStop.accumulate fmt d ctrl src (h a)

end CertiFFI.Card.Execution.Release.Export.Access
