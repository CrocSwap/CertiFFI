/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpLower
public import CertiFFI.Card.Execution.Release.Export.EffectsTerminal
public import CertiFFI.Card.Execution.Release.Export.CheckedFpCompare

/-! # User L2 (M9) Programs built from FP-only effects and total writes. -/

open IsaWitness.Release.Export.Access (FpEntry FpStop)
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

/-- Structural certificate independent of exception entry. Every effect tree excludes
explicit raises, every draw is safe and every terminal continuation returns. -/
inductive FpProgram : Prog → Prop
  | finish {p : Prog} : Prog.Returns p → FpProgram p
  | peek {α : Type} {f : Regs → α} {k : α → Prog} :
      (∀ a, FpProgram (k a)) → FpProgram (.peek f k)
  | choose {α : Type} {site : Nat} {d : Undef α} {k : α → Prog} :
      d.Safe → (∀ a, FpProgram (k a)) → FpProgram (.choose site d k)
  | test {c : State → Bool} {a b : Prog} :
      FpProgram a → FpProgram b → FpProgram (.test c a b)
  | bump {site : Nat} {p : Prog} : FpProgram p → FpProgram (.bump site p)
  | lower {α : Type} {m : Effects α} {k : α → Prog} :
      FpOnly m → (∀ a, FpProgram (k a)) → FpProgram (m.lower k)

namespace FpProgram

theorem stop [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry] {p : Prog} (h : FpProgram p) :
    FpStop p := by
  induction h with
  | finish h => exact CertiFFI.Card.Execution.Release.Export.Access.FpStop.of_returns h
  | peek _ ih => exact IsaWitness.Release.Export.Access.FpStop.peek ih
  | choose hd _ ih => exact IsaWitness.Release.Export.Access.FpStop.choose hd ih
  | test _ _ a b => exact IsaWitness.Release.Export.Access.FpStop.control.test a b
  | bump _ ih => exact IsaWitness.Release.Export.Access.FpStop.control.bump ih
  | lower hm _ ih => exact IsaWitness.Release.Export.Access.FpOnly.lower hm ih

theorem control : ControlClosed FpProgram := ⟨test, bump⟩

theorem writeV {n : Nat} (i : Fin 32) (v : Regs → BitVec n) :
    FpProgram (Impl.SimdReg.writeV i v) := .finish (writeV_returns i v)

theorem scalar (fmt : Format) (dst : Fin 32) (seed : BitVec 128) (v : BitVec fmt.bits) :
    FpProgram (Forms.ScalarFP.finish fmt dst seed v) := .finish (finish_returns _ _ _ _)

theorem rangeTransfer {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog)
    (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, FpProgram (k v)) → FpProgram (step i a k))
    (finish : ∀ a, FpProgram (next a)) :
    FpProgram (Impl.RangeTransfer.program count step accum next) :=
  Impl.RangeTransfer.program_property FpProgram count step accum next each finish

theorem merging (ctrl : Regs → BitVec 64) {k : Bool → Prog}
    (hk : ∀ b, FpProgram (k b)) : FpProgram (askMerging ctrl k) := by
  unfold askMerging Impl.SimdAccess.testRegs
  apply FpProgram.control.test
  · apply SimdControlFacts.askFullA64 FpProgram.control
    intro b
    exact FpProgram.control.test (hk true) (hk false)
  · exact FpProgram.control.test (hk true) (hk false)

theorem fpLane {γ α : Type} (f : Regs → γ) (m : γ → Effects α) (hm : ∀ c, FpOnly (m c))
    {k : α → Prog} (hk : ∀ a, FpProgram (k a)) : FpProgram (.peek f fun c => (m c).lower k) :=
  FpProgram.peek fun c => FpProgram.lower (hm c) hk

open IsaWitness.Forms.Impl.Forms.ScalarFP.NegatedArithmetic
variable {real : Type} [SailReal real]
theorem negate (fmt : Format) (b : Bool) (op : BitVec fmt.bits)
    {k : BitVec fmt.bits → Prog} (hk : ∀ a, FpProgram (k a)) :
    FpProgram (negateProg (real := real) fmt b op k) := by
  unfold negateProg
  split
  · apply FpProgram.peek
    intro ctrl
    exact FpProgram.lower (FpOnly.sign (real := real) true fmt op ctrl) hk
  · exact hk op

variable [SailReal.Laws real]

theorem fusedCore (fmt : Format) (negN negA : Bool) (d : Fin 32)
    (a n m : BitVec fmt.bits) (ctrl : BitVec 64) (seed : BitVec 128) :
    FpProgram (fusedProgCore (real := real) fmt negN negA d a n m ctrl seed) := by
  unfold fusedProgCore
  apply FpProgram.negate
  intro x
  apply FpProgram.negate
  intro y
  exact FpProgram.lower (FpOnly.fpMulAdd (real := real) fmt x y m ctrl true)
    (FpProgram.scalar fmt d seed)

theorem mulCore (fmt : Format) (d : Fin 32) (n m : BitVec fmt.bits)
    (ctrl : BitVec 64) (seed : BitVec 128) :
    FpProgram (mulProgCore (real := real) fmt d n m ctrl seed) := by
  unfold mulProgCore
  apply FpProgram.lower (FpOnly.fpMul (real := real) fmt n m ctrl)
  intro v
  exact FpProgram.negate (real := real) fmt true v (FpProgram.scalar fmt d seed)

end FpProgram
end CertiFFI.Card.Execution.Release.Export.Access
