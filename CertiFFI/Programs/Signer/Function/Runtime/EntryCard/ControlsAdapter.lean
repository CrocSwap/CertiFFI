/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.Standard.ObserverControls
public import CertiFFI.Card.OS.Standard.ObserverKeeps
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Joint

/-! Program-level Tranche 3 consumer for the three entry cards (`LessThanBit`, `IsCanonical`,
and `CT0`):
- Extracts `D-EXTDEBUG` (`ExtDebugQuiet`) and `D-NOPERF` (`EL0.Idle`, `EL0.SpeOff`, `EL0.EL0`)
  directly from entry-card system premises (`os.software` + `run.el0` + `run.aarch64`) without
  duplicating observer premises.
- Connects `Controls F₀` (from `v1Observers.Quiet` and `gb10Chip F₀`) to the entry-card
  `entryControls (MachineProfile s)` predicate and `EntryY.Config`, and derives the shared
  EL0 ID view and feature table `F₀` across both sides of `CT0` via `V1Cfg.gb10Chip_agree`.
- Exhibits joint inhabitation on the concrete entry witnesses (`entryAccessWitness`,
  `iscEntryAccessWitness`). -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Deploy.V1 OSWitness.Standard OSWitness.Standard.V1Cfg
open OSWitness.Chip (idViewOf)
open IsaWitness.Std (State featureAt)
open IsaWitness.Std.Cycle (seeReset)
open IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.OS.Standard
open CertiFFI.Card.Interrupt (MachineProfile Template debugPipe)
open CertiFFI.Programs.Signer.Function.Card.IsCanonical (IscE)
open CertiFFI.Programs.Signer.Spec.Secp256k1 (Scalar)
set_option autoImplicit false
set_option maxRecDepth 40000

/-- Extract `Soft`, `ExtDebugQuiet`, and `Bridge.EL0.EL0` directly from `OsMaintainedPremises`
and `EntryRun` (`os.software` + `run.el0` + `run.aarch64`). -/
theorem observerControlsOfEntry {s : State}
    (os : IsaWitness.Std.Release.OsMaintainedPremises (seeReset s))
    (run : CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun (seeReset s)) :
    Soft (seeReset s) ∧ ExtDebugQuiet (seeReset s) ∧ EL0.EL0 (seeReset s) := by
  have soft : Soft (seeReset s) := Soft.ofMaintained os.software
  exact ⟨soft, extDebug_of_maintained os.software, soft.el0 run.el0 run.aarch64⟩

/-- `LessThanBit` entry contract supplies `Soft`, `ExtDebugQuiet`, and `EL0.EL0` at `seeReset s`. -/
theorem XL.observerControls {r : LaunchRecord} {e : LArgs} {k : LinuxK} {s : State}
    (x : XL r e k s) :
    Soft (seeReset s) ∧ ExtDebugQuiet (seeReset s) ∧ EL0.EL0 (seeReset s) :=
  observerControlsOfEntry x.system.os x.system.run

/-- `IsCanonical` entry contract supplies `Soft`, `ExtDebugQuiet`, and `EL0.EL0` at `seeReset s`. -/
theorem XI.observerControls {r : LaunchRecord} {e : IscE Scalar} {k : LinuxK} {s : State}
    (x : XI r e k s) :
    Soft (seeReset s) ∧ ExtDebugQuiet (seeReset s) ∧ EL0.EL0 (seeReset s) :=
  observerControlsOfEntry x.system.1.1.os x.system.1.1.run

/-- `CT0` entry contract supplies `Soft`, `ExtDebugQuiet`, and `EL0.EL0` on both entries. -/
theorem CT0X.observerControls {r : LaunchRecord} {k₁ k₂ : LinuxK} {s₁ s₂ : State}
    {e₁ e₂ : LArgs} (X : CT0.CT0X r k₁ k₂ s₁ s₂ e₁ e₂) :
    (Soft (seeReset s₁) ∧ ExtDebugQuiet (seeReset s₁) ∧ EL0.EL0 (seeReset s₁)) ∧
    (Soft (seeReset s₂) ∧ ExtDebugQuiet (seeReset s₂) ∧ EL0.EL0 (seeReset s₂)) :=
  ⟨X.left.1.observerControls, X.right.1.observerControls⟩

/-- Joint `Controls F₀` plus independent AArch64 EL0 (`EL = 0`, `nRW = 0`) and `MachineProfile`
directly inhabit `entryControls (MachineProfile entry)` (the predicate carried by `EntryY.Config`
in `LessThanBit`, `IsCanonical`, and `CT0`). -/
theorem entryControls_of_controls {F₀ : ArmFull.Feature → Bool} {entry s : State}
    (ctrl : Controls F₀ s) (el : s.regs.PSTATE.EL = 0#2) (nrw : s.regs.PSTATE.nRW = 0#1)
    (prof : MachineProfile entry s) : entryControls (MachineProfile entry) s :=
  ⟨ctrl.el0 el nrw, prof⟩

/-- Any EL0 state `t` satisfying `entryControls (MachineProfile entry)` (including after
interruption/resume under `Physical.y`) inherits `EL0.Idle`, `EL0.SpeOff`, `featureAt = F₀`, and
`debugPipe` from `Controls F₀ entry`. -/
theorem entryControls_carries {F₀ : ArmFull.Feature → Bool} {entry t : State}
    (ctrl : Controls F₀ entry) (ec : entryControls (MachineProfile entry) t) :
    EL0.Idle t ∧ EL0.SpeOff t ∧ featureAt (resetSeeV42 t).regs = F₀ ∧
      debugPipe (resetSeeV42 t).regs = debugPipe entry.regs := by
  have tmpl := ctrl.template ec.2.replay.1
  exact ⟨ec.1.2.2.1, ec.1.2.2.2, tmpl.2.1, tmpl.2.2⟩

/-- `CT0` shared ID view across any two cores selected by `v1Placement` under `gb10Chip F₀`
and `v1Observers.Quiet`: both cores agree on `idViewOf` (via `V1Cfg.gb10Chip_agree`), share `F₀`,
and present the pinned `OSWitness.Generated` EL0 register triple. -/
theorem CT0.shared_idView {F₀ : ArmFull.Feature → Bool} {c₁ c₂ : Nat} {s₁ s₂ : State}
    (q₁ : v1Observers.Quiet s₁) (q₂ : v1Observers.Quiet s₂)
    (m₁ : c₁ ∈ v1Placement.cpus) (m₂ : c₂ ∈ v1Placement.cpus)
    (h₁ : (gb10Chip F₀).onCore c₁ s₁) (h₂ : (gb10Chip F₀).onCore c₂ s₂) :
    Controls F₀ s₁ ∧ Controls F₀ s₂ ∧
    idViewOf s₁ = idViewOf s₂ ∧ featureAt s₁.regs = featureAt s₂.regs ∧
    (idViewOf s₁).ctr = OSWitness.Generated.ctr ∧
    (idViewOf s₁).dczid = OSWitness.Generated.dczid ∧
    (idViewOf s₁).cntfrq = OSWitness.Generated.cntfrq := by
  obtain ⟨ctrl₁, ctrl₂, ag, f₁, f₂⟩ := Controls.agreeOn_selected q₁ q₂ m₁ m₂ h₁ h₂
  have p₁ := ctrl₁.el0Profile
  exact ⟨ctrl₁, ctrl₂, ag, f₁.trans f₂.symm, p₁.1, p₁.2.1, p₁.2.2⟩

/-- Concrete entry-card non-vacuity (`LessThanBit`): `Soft`, `ExtDebugQuiet`, and `EL0.EL0`
are jointly inhabited at the concrete comparator entry witness. -/
theorem ltbControlsWitness :
    ∃ r e k s, XL r e k s ∧ Soft (seeReset s) ∧ ExtDebugQuiet (seeReset s) ∧ EL0.EL0 (seeReset s) := by
  obtain ⟨r, e, k, s, x, _, _⟩ := entryAccessWitness
  exact ⟨r, e, k, s, x, x.observerControls⟩

/-- Concrete entry-card non-vacuity (`IsCanonical`): `Soft`, `ExtDebugQuiet`, and `EL0.EL0`
are jointly inhabited at the concrete canonical entry witness. -/
theorem iscControlsWitness :
    ∃ r e k s, XI r e k s ∧ Soft (seeReset s) ∧ ExtDebugQuiet (seeReset s) ∧ EL0.EL0 (seeReset s) := by
  obtain ⟨r, e, k, s, x, _, _⟩ := Canonical.iscEntryAccessWitness
  exact ⟨r, e, k, s, x, x.observerControls⟩

/-- `CT0` shared ID view directly citing `OSWitness.Deploy.IdViewSample` + `V1IdViewFacts`
(`Controls.ofSample`): both selected cores satisfy `Controls F₀`, agree on `idViewOf`, share
`F₀`, and belong to the sampled `(cpu, El0Profile)` sweep rows. -/
theorem CT0.shared_idView_of_sample {F₀ : ArmFull.Feature → Bool}
    {rows : List (Nat × IsaWitness.Chip.GB10.El0Profile)}
    (sample : OSWitness.Deploy.IdViewSample IsaWitness.Chip.GB10.cpuIds OSWitness.Generated.el0 rows)
    {c₁ c₂ : Nat} {s₁ s₂ : State}
    (q₁ : v1Observers.Quiet s₁) (q₂ : v1Observers.Quiet s₂)
    (m₁ : c₁ ∈ v1Placement.cpus) (m₂ : c₂ ∈ v1Placement.cpus)
    (h₁ : (gb10Chip F₀).onCore c₁ s₁) (h₂ : (gb10Chip F₀).onCore c₂ s₂) :
    Controls F₀ s₁ ∧ Controls F₀ s₂ ∧
    idViewOf s₁ = idViewOf s₂ ∧ featureAt s₁.regs = featureAt s₂.regs ∧
    (c₁, (⟨(idViewOf s₁).ctr, (idViewOf s₁).dczid, (idViewOf s₁).cntfrq⟩ :
      IsaWitness.Chip.GB10.El0Profile)) ∈ rows ∧
    (c₂, (⟨(idViewOf s₂).ctr, (idViewOf s₂).dczid, (idViewOf s₂).cntfrq⟩ :
      IsaWitness.Chip.GB10.El0Profile)) ∈ rows := by
  obtain ⟨ctrl₁, row₁, _⟩ := Controls.ofSample sample q₁ m₁ h₁
  obtain ⟨ctrl₂, row₂, _⟩ := Controls.ofSample sample q₂ m₂ h₂
  obtain ⟨_, _, ag, f₁, f₂⟩ := Controls.agreeOn_selected q₁ q₂ m₁ m₂ h₁ h₂
  exact ⟨ctrl₁, ctrl₂, ag, f₁.trans f₂.symm, row₁, row₂⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
