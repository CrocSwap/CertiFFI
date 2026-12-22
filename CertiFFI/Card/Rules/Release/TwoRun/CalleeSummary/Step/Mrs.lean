/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3UserSysCallsT.SysRegNonFp
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsDefs
public import IsaWitness.ModelIface.Step.Export.UserUserSysRegErr
/-!
# `Release.TwoRun.CalleeSummary.Step.Mrs`: the run of `mrs Xt, tpidr_el0` (D2309 B2)

`tpidrRead_run`: at EL0, with TME off, no AArch32 above EL0, AArch64 at EL0, and the EL2
fine-grained read trap off (`FgtTpidrOff`: EL2 disabled, or `HCR_EL2.{E2H,TGE} = 11` as under a
VHE host), the keyed read `Call.userSys (.read .tpidr_el0 t)` runs to `.ok` with only `X[t]`
changed, to `TPIDR_EL0` (`setIfInBounds`: `t = 31` writes nothing), and memory kept. The draw
counters advance; nothing else of the state changes.
-/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
set_option autoImplicit false

theorem bumpsState_regs (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs ∧ (BtiStep.bumpsState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

theorem skipState_regs (ks : List Nat) (s : State) :
    (skipState ks s).regs = s.regs ∧ (skipState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

/-- The final write of the read: `X[t] := TPIDR_EL0` from a state with `u`'s registers and memory,
then the EL0 tail. -/
theorem finish [IsaWitness.ModelIface.Step.StepFacts] (t : BitVec 5) (u w : State)
    (hr : w.regs = u.regs) (hm : w.mem = u.mem) (hel0 : u.regs.PSTATE.EL = EL0) :
    ∃ u', X_set (t.toNat : Int) 64 (Register.TPIDR_EL0.get w.regs) w = .ok () u' ∧
      (SysTable.currentELTail 3 3 13 0 2 t).run u' = .ok () u' ∧
      u'.regs = { u.regs with
        gpr := u.regs.gpr.setIfInBounds t.toNat (Register.TPIDR_EL0.get u.regs) } ∧
      u'.mem = u.mem := by
  rw [IsaWitness.Std.Regs.x_write64_total_spec t.toNat _ w (by omega)]
  by_cases ht : t.toNat = 31
  · simp only [ht, ↓reduceIte]
    refine ⟨w, rfl,
      IsaWitness.Std.SysTable.currentELTail_el0 3 3 13 0 2 t w (by rw [hr]; exact hel0), ?_, hm⟩
    have hg : ∀ x : BitVec 64, u.regs.gpr.setIfInBounds 31 x = u.regs.gpr := by
      intro x
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_setIfInBounds]
      split
      · omega
      · rfl
    rw [hg, hr]
  · simp only [ht, ↓reduceIte]
    refine ⟨_, rfl,
      IsaWitness.Std.SysTable.currentELTail_el0 3 3 13 0 2 t _ (by rw [hr]; exact hel0), ?_, hm⟩
    simp only [hr]

/-- **The run of `mrs Xt, tpidr_el0`.** -/
theorem tpidrRead_run [IsaWitness.ModelIface.Step.StepFacts] (t : BitVec 5) (u : State)
    (hTme : featureAt u.regs .FEAT_TME = false) (hel0 : u.regs.PSTATE.EL = EL0)
    (hNo32 : noAArch32Above u.regs) (hAa64 : featureAt u.regs .FEAT_AA64EL0 = true)
    (hFgt : FgtTpidrOff u.regs) :
    ∃ u', (Call.userSys (.read .tpidr_el0 t)).run u = .ok () u' ∧
      u'.regs = { u.regs with
        gpr := u.regs.gpr.setIfInBounds t.toNat (Register.TPIDR_EL0.get u.regs) } ∧
      u'.mem = u.mem := by
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 13#4 0#4 2#3 t 1#1 u hTme
  change ∃ u', (AArch64_CheckSystemAccess 3#2 3#3 13#4 0#4 2#3 t 1#1 >>= fun _ =>
      AArch64_SysRegRead 3 3 13 0 2 t.toNat) u = .ok () u' ∧ _
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.tpidr_el0_read t, IsaWitness.Std.SysTable.rawRead_run]
  let v := skipState [2895, 2896] u
  obtain ⟨hvr, hvm⟩ := skipState_regs [2895, 2896] u
  have hel0v : v.regs.PSTATE.EL = EL0 := by rw [hvr]; exact hel0
  rw [hel0]
  unfold TPIDR_EL0_SysRegRead_512297cd575d98fa
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    v, hel0v, beq_self_eq_true, ↓reduceIte]
  have hEl2Run := el2Enabled_run_u v (by rw [hvr]; exact hNo32) (by rw [hvr]; exact hAa64)
  rw [hEl2Run]
  have hE : SimdAccess.el2At v.regs = SimdAccess.el2At u.regs := by rw [hvr]
  obtain ⟨hwr, hwm⟩ := bumpsState_regs (SimdAccess.el2Sites v.regs) v
  rcases hFgt with h | h
  · simp only [hE, h, Bool.false_eq_true, ↓reduceIte, EStateM.bind, pure, EStateM.pure,
      Bool.false_and, PreSail.readReg_apply]
    obtain ⟨u', hx, htl, hr', hm'⟩ := finish t u _ (hwr.trans hvr) (hwm.trans hvm) hel0
    exact ⟨u', by simp only [hx, htl], hr', hm'⟩
  · rw [hE]
    have hH : Register.HCR_EL2.get (BtiStep.bumpsState (SimdAccess.el2Sites v.regs) v).regs =
        Register.HCR_EL2.get u.regs := by rw [hwr, hvr]
    cases SimdAccess.el2At u.regs
    · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, pure, EStateM.pure,
        Bool.false_and, PreSail.readReg_apply]
      obtain ⟨u', hx, htl, hr', hm'⟩ := finish t u _ (hwr.trans hvr) (hwm.trans hvm) hel0
      exact ⟨u', by simp only [hx, htl], hr', hm'⟩
    · simp only [↓reduceIte, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, hH, h,
        bne_self_eq_false, Bool.false_eq_true, Bool.false_and]
      obtain ⟨u', hx, htl, hr', hm'⟩ := finish t u _ (hwr.trans hvr) (hwm.trans hvm) hel0
      exact ⟨u', by simp only [hx, htl], hr', hm'⟩
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
