/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.Standard.V1Witness
public import CertiFFI.Card.Interrupt.Template
public import IsaWitness.Std.MemModel.Bridge.EL0.Export
public import IsaWitness.Chip.Interface.DeploymentProfile
public import OSWitness.Deploy.IdViewSample
public import OSWitness.Standard.V1IdViewFacts
public import OSWitness.Standard.V1ResumeMaintains

/-! Joint EXTDEBUG / NOPERF / IDVIEW adapter over the existing OSWitness deployment views
(`V1Cfg.linuxCfg_software`, `V1Cfg.v1Maintains`, `V1Cfg.gb10Chip_agree`, `v1Observers`,
`v1Placement`). Projects the 17 maintained control atoms (`ExtDebugQuiet`, MDSCR, SPE, BRBE),
combines SPE-off and idle with the independent `PSTATE.nRW = 0` condition to obtain
`Bridge.EL0.EL0`, and derives the common EL0 ID view across selected cores.
Software and ID projections only: reset values, absence of a debugger since cold reset, hardware
availability, and feature attribution beyond the CTR/DCZID/CNTFRQ reading remain external inputs. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.OS.Standard
open OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux OSWitness.Standard.V1Cfg
open OSWitness.Chip (idViewOf)
open IsaWitness.Std (State Atom featureAt)
open IsaWitness.Std.Cycle (kernelMaintainedCfgAtoms KernelMaintainedCfg)
open IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Interrupt (Template debugPipe)
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
set_option autoImplicit false
set_option maxRecDepth 30000

/-- The seventeen maintained control atoms: nine external-debug controls (`ExtDebugQuiet`),
two `MDSCR_EL1` bits, three SPE enables with no sample in flight, and two BRBE enables. -/
def Soft (s : State) : Prop := ∀ a ∈ kernelMaintainedCfgAtoms, a.holds s.regs = true

/-- The control atoms and the EL0 ID view of the chip. -/
structure Controls (F₀ : ArmFull.Feature → Bool) (s : State) : Prop where
  soft : Soft s
  id : idViewOf s = gb10IdView F₀

variable {F₀ : ArmFull.Feature → Bool} {s s' entry : State}

/-- Producer direction from the deployment observer policy (`D-EXTDEBUG`, `D-NOPERF`). -/
theorem Soft.ofQuiet (q : v1Observers.Quiet s) : Soft s := by
  have off : IsaWitness.Std.Debug.Off s := q.2.1 rfl rfl
  have spe := q.2.2.2.1 rfl
  have brbe := q.2.2.2.2.1 rfl
  have ext := q.2.2.2.2.2 rfl
  intro a ha
  simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ext _ (by simp [kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [kernelMaintainedCfgAtoms])
  · have := off.mdscr.1
    simp only [Atom.holds, beq_iff_eq]
    exact this
  · have := off.mdscr.2
    simp only [Atom.holds, beq_iff_eq]
    exact this
  · exact spe _ (by simp)
  · exact spe _ (by simp)
  · exact spe _ (by simp)
  · exact spe _ (by simp)
  · exact brbe _ (by simp)
  · exact brbe _ (by simp)

/-- Direct projection when full `KernelMaintainedCfg` is already supplied by X/Y. -/
theorem Soft.ofMaintained (h : KernelMaintainedCfg s.regs) : Soft s := h.atoms

/-- Direct projection reusing `V1Cfg.linuxCfg_software` and `KernelMaintainedCfg.atoms`. -/
theorem Soft.ofLinuxCfg (cfg : LinuxCfg s) (q : v1Observers.Quiet s) : Soft s :=
  (linuxCfg_software cfg q).atoms

theorem Controls.ofQuiet (q : v1Observers.Quiet s)
    (core : ∃ c ∈ v1Placement.cpus, (gb10Chip F₀).onCore c s) : Controls F₀ s := by
  obtain ⟨_,_,_,id⟩ := core
  exact ⟨Soft.ofQuiet q,id⟩

theorem Controls.ofMaintained (h : KernelMaintainedCfg s.regs)
    (core : ∃ c ∈ v1Placement.cpus, (gb10Chip F₀).onCore c s) : Controls F₀ s := by
  obtain ⟨_,_,_,id⟩ := core
  exact ⟨Soft.ofMaintained h,id⟩

theorem Soft.software (cfg : LinuxCfg s) (h : Soft s) : KernelMaintainedCfg s.regs :=
  ⟨h,cfg.edscrNonDebug,cfg.mair,cfg.e0pd1⟩

/-- Extract `D-EXTDEBUG` (`ExtDebugQuiet`) from the 17 maintained atoms. -/
theorem Soft.ext (h : Soft s) : ExtDebugQuiet s :=
  fun a m => h a (List.mem_of_mem_take m)

/-- Extract `ExtDebugQuiet` directly from `KernelMaintainedCfg` when X/Y already gives it. -/
theorem extDebug_of_maintained (h : KernelMaintainedCfg s.regs) : ExtDebugQuiet s :=
  (Soft.ofMaintained h).ext

/-- Extract `SPESampleInFlight = false` (`EL0.Idle`) from `Soft`. -/
theorem Soft.idle (h : Soft s) : EL0.Idle s := by
  have a := h (.sysBool .SPESampleInFlight false) (by simp [kernelMaintainedCfgAtoms])
  simpa [EL0.Idle, Atom.holds] using a

/-- Extract `PMBLIMITR_EL1.E = 0` (`EL0.SpeOff`) from `Soft`. -/
theorem Soft.speOff (h : Soft s) : EL0.SpeOff s := by
  have a := h (.sys64 .PMBLIMITR_EL1 0 1 0#1) (by simp [kernelMaintainedCfgAtoms])
  unfold EL0.SpeOff EL0.speKey _get_PMBLIMITR_EL1_Type_E Sail.BitVec.extractLsb BitVec.extractLsb
  simpa [Atom.holds] using a

/-- Combine `Soft` (`Idle` and `SpeOff`) with the independent AArch64 EL0 conditions (`EL = 0`,
`nRW = 0` from `EntryRun.aarch64`) to produce `Bridge.EL0.EL0`. -/
theorem Soft.el0 (h : Soft s) (el : s.regs.PSTATE.EL = 0#2) (nrw : s.regs.PSTATE.nRW = 0#1) :
    EL0.EL0 s :=
  ⟨el, nrw, h.idle, h.speOff⟩

theorem Controls.el0 (h : Controls F₀ s) (el : s.regs.PSTATE.EL = 0#2)
    (nrw : s.regs.PSTATE.nRW = 0#1) : EL0.EL0 s :=
  h.soft.el0 el nrw

/-- Common EL0 ID view across any two states satisfying `Controls F₀`. -/
theorem Controls.common (h : Controls F₀ s) (h' : Controls F₀ s') : idViewOf s = idViewOf s' :=
  h.id.trans h'.id.symm

theorem Controls.features (h : Controls F₀ s) : featureAt s.regs = F₀ :=
  congrArg OSWitness.Chip.IdView.features h.id

/-- The three sampled EL0 registers match the pinned GB10 generated profile (`OSWitness.Generated`). -/
theorem Controls.el0Profile (h : Controls F₀ s) :
    (idViewOf s).ctr = OSWitness.Generated.ctr ∧
    (idViewOf s).dczid = OSWitness.Generated.dczid ∧
    (idViewOf s).cntfrq = OSWitness.Generated.cntfrq := by
  rw [h.id]
  exact ⟨rfl, rfl, rfl⟩

/-- Reuse `V1Cfg.gb10Chip_agree`: any two cores selected by `v1Placement` under `gb10Chip F₀`
and `v1Observers.Quiet` share one EL0 ID view matching `OSWitness.Generated` and `F₀`. -/
theorem Controls.agreeOn_selected {c₁ c₂ : Nat} {s₁ s₂ : State}
    (q₁ : v1Observers.Quiet s₁) (q₂ : v1Observers.Quiet s₂)
    (m₁ : c₁ ∈ v1Placement.cpus) (m₂ : c₂ ∈ v1Placement.cpus)
    (h₁ : (gb10Chip F₀).onCore c₁ s₁) (h₂ : (gb10Chip F₀).onCore c₂ s₂) :
    Controls F₀ s₁ ∧ Controls F₀ s₂ ∧
    idViewOf s₁ = idViewOf s₂ ∧ featureAt s₁.regs = F₀ ∧ featureAt s₂.regs = F₀ := by
  have ag := gb10Chip_agree F₀ v1Placement.cpus c₁ m₁ c₂ m₂ s₁ s₂ h₁ h₂
  have k₁ := Controls.ofQuiet q₁ ⟨c₁, m₁, h₁⟩
  have k₂ := Controls.ofQuiet q₂ ⟨c₂, m₂, h₂⟩
  exact ⟨k₁, k₂, ag, k₁.features, k₂.features⟩

/-- Reuse `V1Cfg.v1Maintains`: one deployment resume supplies `OsMaintainedPremises`,
`Controls F₀`, pinned EL0 register triple, and `featureAt = F₀` together. -/
theorem Controls.ofResume {vvar vdso : OSWitness.Machine.VA} {fa} {k : LinuxK} {tid c : Nat}
    (inv : (linuxOS vvar vdso fa).resumeInv s k tid) (q : v1Observers.Quiet s)
    (mem : c ∈ v1Placement.cpus) (here : (gb10Chip F₀).onCore c s)
    (off : IsaWitness.Std.Cycle.ModelEmulatorOff s) :
    IsaWitness.Std.Release.OsMaintainedPremises s ∧ Controls F₀ s ∧
    (idViewOf s).ctr = OSWitness.Generated.ctr ∧
    (idViewOf s).dczid = OSWitness.Generated.dczid ∧
    (idViewOf s).cntfrq = OSWitness.Generated.cntfrq ∧
    featureAt s.regs = F₀ := by
  have core : ∃ c ∈ v1Placement.cpus, (gb10Chip F₀).onCore c s := ⟨c, mem, here⟩
  have ctrl := Controls.ofQuiet q core
  have prof := ctrl.el0Profile
  exact ⟨v1Maintains inv q core off, ctrl, prof.1, prof.2.1, prof.2.2, ctrl.features⟩

/-- What the entry template carries to a later state. -/
theorem Controls.template (h : Controls F₀ entry) (t : Template entry s) :
    EL0.Idle s ∧ featureAt s.regs = F₀ ∧ debugPipe s.regs = debugPipe entry.regs := by
  have idle := congrArg Register.SPESampleInFlight.get
    (t.fields (.bBool .SPESampleInFlight) (by decide +kernel))
  have feat := congrArg (fun r : Regs => r.FeatureImpl)
    (t.fields (.field .FeatureImpl) (by decide +kernel))
  have i : Register.SPESampleInFlight.get s.regs = Register.SPESampleInFlight.get entry.regs := by
    simpa [IsaWitness.Std.Loc.copy] using! idle
  have f : s.regs.FeatureImpl = entry.regs.FeatureImpl := by
    simpa [IsaWitness.Std.Loc.copy] using! feat
  refine ⟨i.trans h.soft.idle,?_,t.debug⟩
  rw [← h.features]
  funext x
  simp only [featureAt, f]

/-! ### Non-vacuity and negative controls -/

/-- Joint non-vacuity on the concrete GB10 witness state `V1Witness.st`. -/
theorem controls_nonvacuous :
    Controls (featureAt OSWitness.Standard.V1W11M.stM.regs) OSWitness.Standard.V1W11M.stM ∧ EL0.EL0 OSWitness.Standard.V1W11M.stM := by
  have ctrl : Controls (featureAt OSWitness.Standard.V1W11M.stM.regs) OSWitness.Standard.V1W11M.stM :=
    Controls.ofQuiet V1Witness.st_quiet
      ⟨0, by decide, V1Witness.st_matched, V1Witness.st_idView⟩
  exact ⟨ctrl, ctrl.el0 (by decide +kernel) (by decide +kernel)⟩

/-- Negative control (D-EXTDEBUG): enabling `EDSCR.HDE` (bit 14) breaks `ExtDebugQuiet` and `Soft`. -/
theorem neg_extDebug :
    let bad : State := { OSWitness.Standard.V1W11M.stM with regs :=
      { OSWitness.Standard.V1W11M.stM.regs with bank_BitVec_32 := fun r =>
          if r = ._EDSCR then OSWitness.Standard.V1W11M.stM.regs.bank_BitVec_32 ._EDSCR ||| (1#32 <<< 14)
          else OSWitness.Standard.V1W11M.stM.regs.bank_BitVec_32 r } }
    ¬ ExtDebugQuiet bad ∧ ¬ Soft bad := by
  intro bad
  have hne : ¬ ExtDebugQuiet bad := by
    intro h
    have a := h (.sys32 ._EDSCR 14 1 0#1) (by simp [kernelMaintainedCfgAtoms])
    exact absurd a (by decide +kernel)
  exact ⟨hne, fun hs => hne hs.ext⟩

/-- Negative control (D-NOPERF): an in-flight SPE sample breaks `Soft` and `EL0.EL0`. -/
theorem neg_speInFlight :
    let bad : State := { OSWitness.Standard.V1W11M.stM with regs :=
      { OSWitness.Standard.V1W11M.stM.regs with bank_Bool := fun r =>
          if r = .SPESampleInFlight then true else OSWitness.Standard.V1W11M.stM.regs.bank_Bool r } }
    ¬ Soft bad ∧ ¬ EL0.EL0 bad := by
  intro bad
  have hi : ¬ EL0.Idle bad := by
    change ¬ (true = false)
    decide
  exact ⟨fun hs => hi hs.idle, fun he => hi he.2.2.1⟩

/-- Negative control (D-NOPERF): enabling `PMBLIMITR_EL1.E` (bit 0) breaks `Soft` and `EL0.EL0`. -/
theorem neg_speBufEnabled :
    let bad : State := { OSWitness.Standard.V1W11M.stM with regs :=
      { OSWitness.Standard.V1W11M.stM.regs with bank_BitVec_64 := fun r =>
          if r = .PMBLIMITR_EL1 then OSWitness.Standard.V1W11M.stM.regs.bank_BitVec_64 .PMBLIMITR_EL1 ||| 1#64
          else OSWitness.Standard.V1W11M.stM.regs.bank_BitVec_64 r } }
    ¬ Soft bad ∧ ¬ EL0.EL0 bad := by
  intro bad
  have hs : ¬ EL0.SpeOff bad := by
    intro h
    unfold EL0.SpeOff EL0.speKey _get_PMBLIMITR_EL1_Type_E at h
    exact absurd h (by decide +kernel)
  exact ⟨fun hsoft => hs hsoft.speOff, fun he => hs he.2.2.2⟩

/-- Negative control (D-NOPERF independence of `nRW`): `Soft` holds even when `PSTATE.nRW = 1`,
which breaks `EL0.EL0`; `v1Observers.Quiet` alone cannot supply `EntryRun.aarch64`. -/
theorem neg_nrw_independent :
    let bad : State := { OSWitness.Standard.V1W11M.stM with regs :=
      { OSWitness.Standard.V1W11M.stM.regs with PSTATE := { OSWitness.Standard.V1W11M.stM.regs.PSTATE with nRW := 1#1 } } }
    Soft bad ∧ ¬ EL0.EL0 bad := by
  intro bad
  refine ⟨?_, ?_⟩
  · have hgood := controls_nonvacuous.1.soft
    intro a ha
    have := hgood a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact this
  · intro he
    have : (1#1 : BitVec 1) = 0#1 := he.2.1
    exact absurd this (by decide)

/-- Negative control (D-IDVIEW): a mismatched `CTR_EL0` breaks `Controls F₀`. -/
theorem neg_idView_ctr :
    let bad : State := { OSWitness.Standard.V1W11M.stM with regs :=
      { OSWitness.Standard.V1W11M.stM.regs with bank_BitVec_64 := fun r =>
          if r = .CTR_EL0 then OSWitness.Standard.V1W11M.stM.regs.bank_BitVec_64 .CTR_EL0 ^^^ 1#64
          else OSWitness.Standard.V1W11M.stM.regs.bank_BitVec_64 r } }
    ¬ Controls (featureAt OSWitness.Standard.V1W11M.stM.regs) bad := by
  intro bad h
  have eq := congrArg OSWitness.Chip.IdView.ctr h.id
  exact absurd eq (by decide +kernel)

/-- Negative control (D-IDVIEW sample scope): two states with identical sampled
`(CTR_EL0, DCZID_EL0, CNTFRQ_EL0)` triples can still disagree on `featureAt` (`F₀`), so
the EL0 register sample alone cannot certify chip features. -/
theorem neg_idView_sample_not_features :
    ∃ s₁ s₂ : State,
      (idViewOf s₁).ctr = (idViewOf s₂).ctr ∧
      (idViewOf s₁).dczid = (idViewOf s₂).dczid ∧
      (idViewOf s₁).cntfrq = (idViewOf s₂).cntfrq ∧
      featureAt s₁.regs ≠ featureAt s₂.regs := by
  let s₁ := OSWitness.Standard.V1W11M.stM
  let s₂ : State := { s₁ with regs :=
    { s₁.regs with FeatureImpl := s₁.regs.FeatureImpl.map (! ·) } }
  refine ⟨s₁, s₂, rfl, rfl, rfl, ?_⟩
  intro h
  have h0 := congrFun h .FEAT_BTI
  exact absurd h0 (by decide +kernel)

/-! ### Direct OSWitness ID-view sample citation (D2921 / OSW v0.13) -/

/-- Direct citation of `OSWitness.Standard.V1Cfg.gb10IdView_sample`: a selected core under
`v1Observers.Quiet` and `gb10Chip F₀` satisfies `Controls F₀ s`, appears in the sampled
`(cpu, El0Profile)` rows of `IdViewSample cpuIds OSWitness.Generated.el0 rows`, and carries
feature table `F₀`. -/
theorem Controls.ofSample {F₀ : ArmFull.Feature → Bool}
    {rows : List (Nat × IsaWitness.Chip.GB10.El0Profile)}
    (sample : OSWitness.Deploy.IdViewSample IsaWitness.Chip.GB10.cpuIds OSWitness.Generated.el0 rows)
    {c : Nat} {s : State}
    (quiet : v1Observers.Quiet s) (mem : c ∈ v1Placement.cpus)
    (here : (gb10Chip F₀).onCore c s) :
    Controls F₀ s ∧
    (c, (⟨(idViewOf s).ctr, (idViewOf s).dczid, (idViewOf s).cntfrq⟩ :
      IsaWitness.Chip.GB10.El0Profile)) ∈ rows ∧
    (idViewOf s).features = F₀ :=
  ⟨Controls.ofQuiet quiet ⟨c, mem, here⟩,
   OSWitness.Standard.V1Cfg.gb10IdView_sample sample mem here⟩

/-- Direct citation of `OSWitness.Standard.V1Cfg.v1Resume_sample`: at any v1 resume state on a
selected core, the resume invariant, observer policy, chip, and emulator-off switch supply
`OsMaintainedPremises s`, `Controls F₀ s`, the sampled EL0 row membership, and `F₀`. -/
theorem Controls.ofResumeSample (vvar vdso : OSWitness.Machine.VA) (fa)
    {F₀ : ArmFull.Feature → Bool}
    {rows : List (Nat × IsaWitness.Chip.GB10.El0Profile)}
    (sample : OSWitness.Deploy.IdViewSample IsaWitness.Chip.GB10.cpuIds OSWitness.Generated.el0 rows)
    {s : State} {k : OSWitness.Linux.LinuxK} {tid c : Nat}
    (inv : (OSWitness.Linux.linuxOS vvar vdso fa).resumeInv s k tid)
    (quiet : v1Observers.Quiet s) (mem : c ∈ v1Placement.cpus)
    (here : (gb10Chip F₀).onCore c s) (off : IsaWitness.Std.Cycle.ModelEmulatorOff s) :
    IsaWitness.Std.Release.OsMaintainedPremises s ∧
    Controls F₀ s ∧
    (c, (⟨(idViewOf s).ctr, (idViewOf s).dczid, (idViewOf s).cntfrq⟩ :
      IsaWitness.Chip.GB10.El0Profile)) ∈ rows ∧
    (idViewOf s).features = F₀ := by
  have h := OSWitness.Standard.V1Cfg.v1Resume_sample vvar vdso fa sample inv quiet mem here off
  exact ⟨h.1, Controls.ofQuiet quiet ⟨c, mem, here⟩, h.2.1, h.2.2⟩

/-- Concrete non-vacuity of `IdViewSample` over the 20 GB10 CPU IDs (`IsaWitness.Chip.GB10.cpuIds`)
and pinned `OSWitness.Generated.el0`. -/
theorem idViewSample_gb10_nonvacuous :
    OSWitness.Deploy.IdViewSample IsaWitness.Chip.GB10.cpuIds OSWitness.Generated.el0
      (IsaWitness.Chip.GB10.cpuIds.map fun c => (c, OSWitness.Generated.el0)) :=
  ⟨by decide, by decide, rfl⟩

end CertiFFI.Card.OS.Standard
end
