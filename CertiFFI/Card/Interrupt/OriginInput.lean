/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.OriginRegs
public import CertiFFI.Card.Interrupt.OriginScope

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open IsaWitness.Chip IsaWitness.ModelIface.Model
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem resetOriginRegs (s : State) : OriginRegsEq s.regs (resetSeeV42 s).regs where
  el := rfl
  nrw := rfl
  feat := rfl
  variant := rfl
  b64 _ _ := rfl
  b128 _ _ := rfl
  b32 _ _ := rfl
  b2 _ _ := rfl
  bInt i hi := by cases i <;> first | rfl | contradiction
  bBool _ _ := rfl
  bSignal _ _ := rfl
  edscr_hde := rfl

theorem MachineProfile.origins {entry s : State}
    (h : MachineProfile entry s) (facts : Entry.CoreFacts entry.regs)
    (base : IsaWitness.Std.MemModel.Bridge.EL0.EL0 s) :
    OriginControls s := by
  have ready := h.early.ready
  have gcs : featureAt s.regs .FEAT_AA64EL3 = true ∧
      _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1 :=
    ⟨h.feature facts (by simp [Entry.claimRows]),
      h.early.gcsEnRes0 (h.disabled facts (by simp [Entry.claimRows]))⟩
  have b : Origin.Base s := Origin.Base.ofOff
    ⟨ready.el0,ready.aarch64,ready.noAArch32Above,ready.securityEncoding,ready.aa64el0,
      ready.census.pmuCounters⟩ h.off h.nonSecure
  refine ⟨base.1,base.2.1,base.2.2.1,base.2.2.2,?_,fun _ g => Origin.cfgSame g,
    fun _ _ _ _ x y => originUniform x y,fun _ _ cfg => originBounds cfg,
    originPage s,?_,?_,fun _ g _ _ run => Origin.secState g b run,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,gcs⟩
  · intro v
    rw [← (WalkFrame.reset s).cfg v]
    exact Option.isSome_iff_exists.mp (h.backing.cfg v)
  · intro u m v acc c regs taken cfg el ss kind plain
    have start : ScopeStart s :=
      ⟨base.1,base.2.1,ready.aa64el0,ready.noAArch32Above,base.2.2.1,h.mmu,h.dataAtStart⟩
    exact originScope start (h.replay.2.2.2.1 v c cfg) regs taken (Origin.cfgSame (u := u) regs)
      cfg el ss kind plain (Origin.curSS (u := {u with mem := m}) regs b)
      (Origin.debugQuiet (u := {u with mem := m}) regs b)
  · rintro a ⟨v,read⟩
    exact h.noGic read
  all_goals exact h.disabled facts (by simp [Entry.claimRows])

end CertiFFI.Card.Interrupt
end
