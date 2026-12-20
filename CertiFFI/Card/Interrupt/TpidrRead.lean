/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Mrs

/-! The exact state after the keyed read of the thread pointer. -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step

namespace CertiFFI.Card.Interrupt.Tpidr
set_option autoImplicit false

/-- Write the thread pointer to `X[t]`. -/
def put (t : BitVec 5) (w : State) : State :=
  if t.toNat = 31 then w else
    { w with regs := { w.regs with
        gpr := w.regs.gpr.setIfInBounds t.toNat (Register.TPIDR_EL0.get w.regs) } }

/-- The draw counters the read advances. -/
def counted (u : State) : State :=
  BtiStep.bumpsState (SimdAccess.el2Sites (skipState [2895, 2896] u).regs)
    (skipState [2895, 2896] u)

theorem finish [IsaWitness.ModelIface.Step.StepFacts] (t : BitVec 5) (w : State)
    (el : w.regs.PSTATE.EL = EL0) :
    X_set (t.toNat : Int) 64 (Register.TPIDR_EL0.get w.regs) w = .ok () (put t w) ∧
      (SysTable.currentELTail 3 3 13 0 2 t).run (put t w) = .ok () (put t w) := by
  rw [IsaWitness.Std.Regs.x_write64_total_spec t.toNat _ w (by omega)]
  refine ⟨rfl, IsaWitness.Std.SysTable.currentELTail_el0 3 3 13 0 2 t _ ?_⟩
  unfold put
  split
  · exact el
  · exact el

theorem run [IsaWitness.ModelIface.Step.StepFacts] (t : BitVec 5) (u : State)
    (hTme : featureAt u.regs .FEAT_TME = false) (hel0 : u.regs.PSTATE.EL = EL0)
    (hNo32 : noAArch32Above u.regs) (hAa64 : featureAt u.regs .FEAT_AA64EL0 = true)
    (hFgt : FgtTpidrOff u.regs) :
    (Call.userSys (.read .tpidr_el0 t)).run u = .ok () (put t (counted u)) := by
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 13#4 0#4 2#3 t 1#1 u hTme
  change (AArch64_CheckSystemAccess 3#2 3#3 13#4 0#4 2#3 t 1#1 >>= fun _ =>
      AArch64_SysRegRead 3 3 13 0 2 t.toNat) u = _
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.tpidr_el0_read t, IsaWitness.Std.SysTable.rawRead_run]
  let v := skipState [2895, 2896] u
  obtain ⟨hvr, hvm⟩ := CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.skipState_regs [2895, 2896] u
  have hel0v : v.regs.PSTATE.EL = EL0 := by rw [hvr]; exact hel0
  rw [hel0]
  unfold TPIDR_EL0_SysRegRead_512297cd575d98fa
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    v, hel0v, beq_self_eq_true, ↓reduceIte]
  have hEl2Run := el2Enabled_run_u v (by rw [hvr]; exact hNo32) (by rw [hvr]; exact hAa64)
  rw [hEl2Run]
  have hE : SimdAccess.el2At v.regs = SimdAccess.el2At u.regs := by rw [hvr]
  obtain ⟨hwr, hwm⟩ := CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.bumpsState_regs (SimdAccess.el2Sites v.regs) v
  obtain ⟨hx, htl⟩ := finish t (counted u) (by
    show (BtiStep.bumpsState (SimdAccess.el2Sites v.regs) v).regs.PSTATE.EL = EL0
    rw [hwr]; exact hel0v)
  have hx' : X_set (t.toNat : Int) 64
      (Register.TPIDR_EL0.get (BtiStep.bumpsState (SimdAccess.el2Sites v.regs) v).regs)
      (BtiStep.bumpsState (SimdAccess.el2Sites v.regs) v) = .ok () (put t (counted u)) := hx
  rcases hFgt with h | h
  · simp only [hE, h, Bool.false_eq_true, ↓reduceIte, EStateM.bind, pure, EStateM.pure,
      Bool.false_and, PreSail.readReg_apply]
    rw [hx']; exact htl
  · rw [hE]
    have hH : Register.HCR_EL2.get (BtiStep.bumpsState (SimdAccess.el2Sites v.regs) v).regs =
        Register.HCR_EL2.get u.regs := by rw [hwr, hvr]
    cases SimdAccess.el2At u.regs
    · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, pure, EStateM.pure,
        Bool.false_and, PreSail.readReg_apply]
      rw [hx']; exact htl
    · simp only [↓reduceIte, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, hH, h,
        bne_self_eq_false, Bool.false_eq_true, Bool.false_and]
      rw [hx']; exact htl

end CertiFFI.Card.Interrupt.Tpidr
end
