/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitStpGpr
public import IsaWitness.Release.Export.KitLdpPostGpr
public import IsaWitness.Release.Export.SvebUserFrameV1
/-!
# `Release.TwoRun.CalleeSummary.Step.PairKeep`: the SP-writing pair forms keep the vector/extra
    frame (D2309)

`KitStp.stpRegs` (STP pre-index) and `KitLdpPost.postRegs` (LDP post-index) write GPRs, `SP_EL0`
and the SPE sample only: `V0`-`V31` and `ExtraKept` (`FPCR`, `DIT`, `SSBS`, `TPIDR_EL0`,
`TPIDRRO_EL0`) are unchanged. Additions only.
-/
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_refl extraKept_trans extraKept_writeX64)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open IsaWitness.Release.Export IsaWitness.Release.Export.SvebM1b IsaWitness.ModelIface.Model
set_option autoImplicit false

theorem wx_Z (d : BitVec 5) (v : BitVec 64) (r : ArmFull.Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r)._Z = r._Z := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> rfl
/-- The SPE tail keeps the frame. -/
theorem spe_keep (r r3 : ArmFull.Regs) (h : r3._Z = r._Z ∧ ExtraKept r r3) :
    (if Register.SPESampleInFlight.get r3 then IsaWitness.Forms.Impl.LdstKit.speGPR r3
      else r3)._Z = r._Z ∧
    ExtraKept r (if Register.SPESampleInFlight.get r3 then IsaWitness.Forms.Impl.LdstKit.speGPR r3
      else r3) := by
  by_cases hs : Register.SPESampleInFlight.get r3 = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    exact ⟨h.1, extraKept_trans h.2 (extraKept_refl r3)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact h

/-- **`stpRegs` keeps the vector registers and `ExtraKept`.** -/
theorem stpRegs_keep (Rn : BitVec 5) (wb : Bool) (a : BitVec 64) (r : ArmFull.Regs) :
    (IsaWitness.Release.Export.KitStp.stpRegs Rn wb a r)._Z = r._Z ∧ ExtraKept r (IsaWitness.Release.Export.KitStp.stpRegs Rn wb a r) := by
  have h3 : (if wb then (if Rn.toNat = 31 then { r with SP_EL0 := a }
      else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r) else r)._Z = r._Z ∧
      ExtraKept r (if wb then (if Rn.toNat = 31 then { r with SP_EL0 := a }
      else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r) else r) := by
    cases wb
    · exact ⟨rfl, extraKept_refl r⟩
    · by_cases hR : Rn.toNat = 31
      · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hR)]
        exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false hR)]
        exact ⟨wx_Z _ _ _, extraKept_writeX64 _ _ _⟩
  exact spe_keep r _ h3

/-- **`postRegs` keeps the vector registers and `ExtraKept`.** -/
theorem postRegs_keep (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : ArmFull.Regs) :
    (IsaWitness.Release.Export.KitLdpPost.postRegs Rt Rt2 Rn a v r)._Z = r._Z ∧
      ExtraKept r (IsaWitness.Release.Export.KitLdpPost.postRegs Rt Rt2 Rn a v r) := by
  have key : ∀ r2 : ArmFull.Regs, r2._Z = r._Z → ExtraKept r r2 →
      (if Rn.toNat = 31 then { r2 with SP_EL0 := a }
        else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r2)._Z = r._Z ∧
      ExtraKept r (if Rn.toNat = 31 then { r2 with SP_EL0 := a }
        else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r2) := by
    intro r2 hz hx
    by_cases hR : Rn.toNat = 31
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
      exact ⟨hz, extraKept_trans hx ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
      exact ⟨(wx_Z _ _ _).trans hz, extraKept_trans hx (extraKept_writeX64 _ _ _)⟩
  exact spe_keep r _ (key _ ((wx_Z _ _ _).trans (wx_Z _ _ _))
    (extraKept_trans (extraKept_writeX64 _ _ _) (extraKept_writeX64 _ _ _)))

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
