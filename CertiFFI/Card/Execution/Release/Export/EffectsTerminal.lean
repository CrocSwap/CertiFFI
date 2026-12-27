/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpLower
public import IsaWitness.Release.Export.UserFpOnlyConversions

/-! # User L2 (M9) Successful scalar FP write continuations. -/

open IsaWitness.Release.Export.Access (FpStop)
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

theorem FpStop.of_returns {p : Prog} (h : Prog.Returns p) : FpStop p := by
  intro x s _ e t he
  obtain ⟨u,ok⟩ := h s
  rw [ok] at he
  cases he

private theorem closed : ControlClosed Prog.Returns where
  test := by
    intro c y n hy hn s
    rw [run_test_l2]
    split
    · exact hy s
    · exact hn s
  bump := by
    intro site p hp s
    rw [run_bump_l2]
    exact hp _

private theorem store {n : Nat} (i : Fin 32) (v : State → BitVec n) (l : Regs → Int) :
    Prog.Returns (Impl.SimdReg.storeWith i v l) :=
  Prog.returns_of_nil (.choose fun _ => .setRegs .done) (.choose fun _ => .setRegs .done)
    ⟨trivial, fun _ => trivial⟩

theorem writeV_returns {n : Nat} (i : Fin 32) (value : Regs → BitVec n) :
    Prog.Returns (Impl.SimdReg.writeV i value) :=
  closed.test (lengthSetup closed true (askEnabled closed fun _ => store _ _ _))
    (lengthSetup closed false (askEnabled closed fun _ => store _ _ _))

theorem finish_returns (fmt : Format) (dst : Fin 32) (seed : BitVec 128)
    (v : BitVec fmt.bits) : Prog.Returns (Forms.ScalarFP.finish fmt dst seed v) :=
  writeV_returns _ _

theorem convert_returns (fmt : Format) (d : Fin 32) (merge : Bool) (seed : BitVec 128)
    (v : BitVec fmt.bits) : Prog.Returns (Convert.writeback fmt d merge seed v) := by
  unfold Convert.writeback
  split
  · exact finish_returns fmt d seed v
  · exact writeV_returns d _

theorem gpr_returns (sites : List Nat) (d : BitVec 5) (v : Regs → BitVec 64) :
    Prog.Returns (Impl.GprResult.prog sites d v) :=
  closed.bumps _ (fun _ => ⟨_, rfl⟩)

theorem toInt_returns (sz : Convert.IntSize) (d : BitVec 5) (v : BitVec sz.bits) :
    Prog.Returns (Forms.ScalarFP.ToInt.writeback sz d v) := gpr_returns _ _ _

theorem javascript_returns (dst : BitVec 5) (result : JavaScriptToInt.Result) :
    Prog.Returns (JavaScriptToInt.finish dst result) := by
  intro s
  rw [JavaScriptToInt.finish, run_setRegs_l2]
  exact gpr_returns _ _ _ _

theorem compare_returns (sample : Option Bool) (flags : BitVec 4) :
    Prog.Returns (Compare.finish sample flags) := by
  intro s
  rw [Compare.finish, run_setRegs_l2]
  cases sample with
  | none => exact ⟨_, rfl⟩
  | some b =>
    change ∃ t, (Impl.Forms.Conditional.sampleProg b).run _ = .ok () t
    rw [Impl.Forms.Conditional.sampleProg, run_test_l2]
    split <;> exact ⟨_, rfl⟩

end CertiFFI.Card.Execution.Release.Export.Access
