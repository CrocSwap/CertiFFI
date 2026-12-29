/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OpenDoor.bigger
public import OpenDoor.bigger.Paths
public import CertiFFI.Card.Entry.CallSafety.SimdLift
public import CertiFFI.Card.Entry.CallSafety.WorksVectorEnd
public import CertiFFI.Card.Entry.CallSafety.WorksWrite

/-! The three instructions of `bigger` return 1 in w0 exactly when d0 is greater than d1.
The comparison treats unordered operands as false. FPCR must be zero and FPSR may change. -/
@[expose] public noncomputable section
namespace OpenDoor.bigger
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Release.Export.FpValue
open Claim.Memory Claim.Memory.WriteGen Steps.bigger
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The call uses the default floating-point controls. -/
def allowed (s : State) (_ : Ins []) (_ : Rows []) : Prop := s.regs.FPCR = 0#64

/-- The C comparison returns one for greater and zero for every other outcome. -/
def value (s : State) (_ : Ins []) (_ : Rows []) : BitVec 32 × Outs [] × Results [] :=
  (if greater (readDouble (Simd.bank s) 0) (readDouble (Simd.bank s) 1) then 1#32 else 0#32, (), ())

/-- The word written by CSET when its input flags are `fl`. -/
def selected (s : State) (fl : BitVec 4) : BitVec 64 :=
  IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands ⟨0,31,13,31,0⟩)
    (snapRegs (Steps.bigger.site image 1) s.regs.gpr s.regs.SP_EL0 fl)

/-- CSET writes one for the greater flags and zero for unordered, equal or less. -/
theorem selected_gt (s : State) (a b : BitVec 64) :
    (selected s (compareFlags a b)).extractLsb' 0 32 = if greater a b then 1#32 else 0#32 := by
  unfold compareFlags greater
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  repeat' first | rfl | split | grind

/-- The call returns after FCMPE, CSET and RET and leaves x1 through x30 unchanged. -/
theorem result : WorksVector code [] [] [] [] [] false 1 (.bits 0 0 32) [] allowed
    (fun _ _ _ => 0) (some fun _ _ _ => 3) value := by
  intro plan E s l good det enter _ xs _ ys _ fp n all _ _ enabled low lr
  let x : Simd.Snap := ⟨initial s, Simd.bank s⟩
  let fl := compareFlags (readDouble x.v 0) (readDouble x.v 1)
  let y := SimdRecord.compared x fl
  have placed : Loaded image plan E := l
  obtain ⟨u, log, at1, snap⟩ := vector0.step placed good det s (InAreas all) x s enter
    ⟨⟨startSnap s, rfl, enabled⟩, fp⟩
  have next := SimdRecord.withFp (SimdRecord.Contract.lift placed keeps
    (fun _ l' => path0.body (img := image) l' good det s (InAreas all) y.core rfl) y.v)
  obtain ⟨v, more, at2, after⟩ := next u at1 snap
  let g := s.regs.gpr.setIfInBounds 0 (selected s fl)
  have kept : Claim.Kept 1 s g := by
    intro j hj h
    simp [g, show 0 ≠ j by omega]
  obtain ⟨t, steps, stop, final⟩ := SimdRecord.finishFp (i := 2) placed good det
    (by decide +kernel) at2 after (log.append more) low ((kept 30 (by decide) (by decide)).trans lr)
  obtain ⟨⟨⟨walk, regs, sp, _, mem⟩, bank, still⟩, _⟩ := final
  refine ⟨3, t, fun _ h => Option.some.inj h, steps, stop, ?_, still, g, Claim.memory s,
    ⟨walk, regs, sp, trivial, mem⟩, kept, ?_, (fun _ h => nomatch h), OthersUnchanged.start s _, trivial, trivial⟩
  · rw [bank]; exact Simd.Frame.refl _
  · change g[0].extractLsb' 0 32 = (value s xs ys).1
    have h : g[0] = selected s fl := by simp [g]
    rw [h]
    exact selected_gt s _ _

/-- The same answer holds on every uninterrupted run. -/
theorem every_run : type_of% (WorksVector.always result) := WorksVector.always result

end OpenDoor.bigger
end
