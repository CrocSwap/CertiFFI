/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CoreFrame
public import CertiFFI.Card.Rules.Release.Export.SvebEnvRebuild

/-!
# `Release.TwoRun.CoreFrameOff`: `Debug.Off` kept by the SEE and GPR writes

`debugOff_transport`: `Debug.Off` moves to a state whose debug-relevant registers agree
(`MDSCR_EL1`, the `EDSCR` view, `OSECCR_EL1`, `EDECR`, `SPESampleInFlight`) and which is a
non-secure user context with kernel-maintained configuration (the SPE and BRBE answers are
rebuilt by `speOff_of_regs` / `brbeOff_of_regs`). Instances: `debugOff_seeSet` (a `SEE` write of
any value) and `debugOff_writeX64` (an `X[d]` write). Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

theorem atom_holds_seeSet (v : Int) (r : Regs) (a : Atom)
    (ha : ∀ k v', a = .sysInt k v' → k ≠ .SEE) : a.holds (Register.SEE.set v r) = a.holds r := by
  cases a with
  | sysInt k v' =>
    have hk := ha k v' rfl
    simp [Atom.holds, Register.SEE, Regs.ref_Int, RegMap.set, hk]
  | _ => rfl

theorem kmcAtoms_noSee : ∀ a ∈ IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms,
    ∀ k v', a = .sysInt k v' → k ≠ .SEE := by
  intro a ha k v' he
  subst he
  simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms] at ha

theorem atom_holds_gprSet (r : Regs) (g : Vector (BitVec 64) 31) (a : Atom) :
    a.holds { r with gpr := g } = a.holds r := by
  cases a <;> rfl

theorem kmc_seeSet (v : Int) {r : Regs} (hk : IsaWitness.Std.Cycle.KernelMaintainedCfg r) :
    IsaWitness.Std.Cycle.KernelMaintainedCfg (Register.SEE.set v r) := by
  obtain ⟨atoms, ed, mair, e0⟩ := hk
  refine ⟨fun a ha => (atom_holds_seeSet v r a (kmcAtoms_noSee a ha)).trans (atoms a ha), ?_,
    mair, e0⟩
  rw [atom_holds_seeSet _ _ _ (by intro _ _ h; cases h),
    atom_holds_seeSet _ _ _ (by intro _ _ h; cases h)]
  exact ed

theorem kmc_gprSet {r : Regs} (g : Vector (BitVec 64) 31)
    (hk : IsaWitness.Std.Cycle.KernelMaintainedCfg r) :
    IsaWitness.Std.Cycle.KernelMaintainedCfg { r with gpr := g } := by
  obtain ⟨atoms, ed, mair, e0⟩ := hk
  refine ⟨fun a ha => (atom_holds_gprSet r g a).trans (atoms a ha), ?_, mair, e0⟩
  rw [atom_holds_gprSet, atom_holds_gprSet]; exact ed

theorem debugOff_transport {s t : State} (hoff : Debug.Off s) (hu : Debug.UserCtx t)
    (hNS : NonSecureCycle t.regs) (hk : IsaWitness.Std.Cycle.KernelMaintainedCfg t.regs)
    (hmd : Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get s.regs)
    (heb : Exception.edscrB t.regs = Exception.edscrB s.regs)
    (hos : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs)
    (hed : Register.EDECR.get t.regs = Register.EDECR.get s.regs)
    (hsp : Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs) :
    Debug.Off t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨wv, hw, hde, tda, st⟩ := hoff.noHalt.edscr
  have ew := CertiFFI.Card.Rules.Release.Export.CycleKeepsUser.answers_unique hw
    (IsaWitness.Std.Debug.edscr_answers s)
  have e0 := CertiFFI.Card.Rules.Release.Export.CycleKeepsUser.answers_unique hoff.noHalt.edeccr
    (IsaWitness.Std.Debug.edeccr_answers s)
  have hecc := IsaWitness.Std.Debug.edeccr_answers t
  rw [show BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32 = 0#32 by
    rw [hos]; exact e0.symm] at hecc
  refine ⟨hmd ▸ hoff.mdscr, ⟨⟨Exception.edscrB t.regs, IsaWitness.Std.Debug.edscr_answers t, ?_,
      ?_, ?_⟩, hecc, hed ▸ hoff.noHalt.edecr⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hu hNS hk,
    hsp ▸ hoff.speIdle,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hu hNS hk⟩
  · rw [heb, ← ew]; exact hde
  · rw [heb, ← ew]; exact tda
  · rw [heb, ← ew]; exact st

theorem debugOff_seeSet {s : State} (v : Int) (hoff : Debug.Off s) (hu : Debug.UserCtx s)
    (hNS : NonSecureCycle s.regs) (hk : IsaWitness.Std.Cycle.KernelMaintainedCfg s.regs) :
    Debug.Off { s with regs := Register.SEE.set v s.regs } :=
  debugOff_transport hoff ((userCtx_seeSet s v).2 hu) hNS (kmc_seeSet v hk) rfl rfl rfl rfl rfl

theorem debugOff_writeX64 {s : State} (d : BitVec 5) (x : BitVec 64) (hoff : Debug.Off s)
    (hu : Debug.UserCtx s) (hNS : NonSecureCycle s.regs)
    (hk : IsaWitness.Std.Cycle.KernelMaintainedCfg s.regs) :
    Debug.Off { s with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs } := by
  have hu' := (userCtx_writeX64 s d x).2 hu
  obtain ⟨g, hg⟩ := writeX64_eq d x s.regs
  revert hu'
  simp only [hg]
  intro hu'
  exact debugOff_transport hoff hu' hNS (kmc_gprSet g hk) rfl rfl rfl rfl rfl

end CertiFFI.Card.Rules.Release.TwoRun
