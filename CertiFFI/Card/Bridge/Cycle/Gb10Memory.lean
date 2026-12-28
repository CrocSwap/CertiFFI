/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunBridgeCycleGb10Memory
public import CertiFFI.Card.Bridge.Cycle.EntryRam
public import CertiFFI.Card.Bridge.Cycle.MemoryCover
public import IsaWitness.Release.Export.ModelRamFrame
public import OSWitness.Deploy.LinuxMapAll

/-! Data-memory backing from a domain of physical bytes inside the captured GB10 System RAM
(`IsaWitness.Release.Export.Gb10Ram`, premise row `M-MEMCOVER-GB10`).

The device-exclusion (`isMMIO = false`) and 38-bit address bounds (`< 2 ^ 38`) follow from the
seven captured 4 KiB page-frame ranges via `ModelRamFrame.ofGb10`.
`Gb10Memory.ofLinuxMapAll` bridges Doug-approved `D-LINUXMAP-WALK-ALL` (`WalkAllRamOn`) and
`D-LINUXMAP-PAGES-ALL` (`PagesAllRamOn`) together with `MemoryCover` (`ReadDescDisjoint`,
VHE `SCTLR_EL2.E0E = 0`, low/upper `cfgAt`, and `EL0E0pd1` + `FEAT_RME = false` upper-half
vacuity) to discharge `Gb10Memory`, `ModelRam`, and `DataMemoryBacked` with zero extra premises. -/
open IsaWitness.Release.Export.Bridge.Cycle (Gb10Memory WalkTablePage)
open IsaWitness.Release.Export.Bridge.Cycle.Gb10Memory (inside little pages present total walk)
@[expose] public noncomputable section
namespace CertiFFI.Card.Bridge.Cycle
open ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.LdstKit.BigEnd (bigEndPre)
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export
open OSWitness.Deploy.LinuxMapAll
set_option autoImplicit false

variable {u t : State} {ram table : Nat → Prop}

/-- No byte of the domain is a device byte or lies at or above `2 ^ 38`. -/
theorem Gb10Memory.ordinary (h : Gb10Memory u ram table) {a : Nat} (m : ram a) :
    Translate.isMMIO a = false ∧ a < 2 ^ 38 :=
  ⟨(h.inside a m).notDevice, (h.inside a m).small⟩

/-- The domain stays a model RAM domain in any state that keeps its bytes. -/
theorem Gb10Memory.keep (h : Gb10Memory u ram table)
    (present : ∀ a, ram a → a ∈ u.mem → a ∈ t.mem) : ModelRam t ram :=
  ModelRamFrame.keep h.model present

private theorem pageBase_offset_eq_ends (d i : Nat) (hi : i < 8) :
    pageBase (d + i) = pageBase d ∨ pageBase (d + i) = pageBase (d + 7) := by
  unfold pageBase
  omega

/-- Construct `Gb10Memory u ram (WalkTablePage u)` directly from the Doug-approved D2930
low-half deployment predicates (`WalkAllRamOn`, `PagesAllRamOn`), `M-MEMCOVER-GB10` (`inside`),
`M-MEMCOVER` (`present`), `ReadDescDisjoint`, `EL0E0pd1` + `FEAT_RME = false`, low/upper
`cfgAt`, and VHE `SCTLR_EL2.E0E = 0`. -/
theorem Gb10Memory.ofLinuxMapAll
    (inside : ∀ a, ram a → Gb10Ram.InRam a)
    (present : ∀ a, ram a → a ∈ u.mem)
    (hlow : ∀ va : BitVec 64, va.getLsbD 55 = false → (cfgAt u va).isSome)
    (hupper : (cfgAt u (1#64 <<< 55)).isSome)
    (hwalk : WalkAllRamOn ram u)
    (hpages : PagesAllRamOn ram u)
    (hrdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (he0pd : IsaWitness.Std.Cycle.EL0E0pd1 u.regs)
    (hrme : featureAt u.regs .FEAT_RME = false)
    (hpre : bigEndPre u.regs)
    (hnv2 : featureAt u.regs .FEAT_NV2 = false)
    (hhost : IsaWitness.Std.SimdAccess.hostAt u.regs = true)
    (he0e : _get_SCTLRType_E0E (Register.SCTLR_EL2.get u.regs) = 0#1) :
    Gb10Memory u ram (WalkTablePage u) where
  inside := inside
  present := present
  total := by
    obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (hlow 0#64 (by decide))
    exact IsaWitness.Release.Export.Bridge.Cycle.MemoryCover.cfgAt_total_of_pair hc₀ (by decide) hupper
  walk := by
    intro va c hc a d hd i hi
    cases h55 : va.getLsbD 55 with
    | false =>
      exact ⟨hwalk va c h55 hc a d hd i hi, ⟨va, c, a, d, i, hc, hd, hi, rfl⟩⟩
    | true =>
      have hc_e0pd := MemoryCover.upper_e0pd hc h55 hrme he0pd
      have hempty := IsaWitness.Release.Export.Bridge.Cycle.MemoryCover.upper_walk_empty c (memOf u) a va hc_e0pd
      rw [hempty] at hd
      cases hd
  pages := by
    intro va c hc a hf alt halt pa attrs ng gp hok
    cases h55 : va.getLsbD 55 with
    | false =>
      refine ⟨hpages va c h55 hc a hf alt halt pa attrs ng gp hok, ?_⟩
      intro hw ⟨va', c', a', d', i', hc', hd', hi', hpb⟩
      have htp := IsaWitness.Release.Export.Bridge.Cycle.MemoryCover.tablesProtected_of_readDescDisjoint hrdd
        va c hc a hf hw alt halt pa attrs ng gp hok va' c' hc' a' d' hd'
      rcases pageBase_offset_eq_ends d' i' hi' with heq | heq
      · rw [heq] at hpb; exact htp.2 hpb
      · rw [heq] at hpb; exact htp.1 hpb
    | true =>
      have hc_e0pd := MemoryCover.upper_e0pd hc h55 hrme he0pd
      exact (IsaWitness.Release.Export.Bridge.Cycle.MemoryCover.upper_alts_fault c (memOf u) a va hc_e0pd alt halt pa attrs ng gp hok).elim
  little := IsaWitness.Release.Export.Bridge.Cycle.MemoryCover.littleEndian_of_vhe_e0e hpre hnv2 hhost he0e

/-- Direct `DataMemoryBacked u` discharge from `Gb10Memory.ofLinuxMapAll`. -/
theorem dataMemoryBacked_of_gb10_linuxMapAll
    (inside : ∀ a, ram a → Gb10Ram.InRam a)
    (present : ∀ a, ram a → a ∈ u.mem)
    (hlow : ∀ va : BitVec 64, va.getLsbD 55 = false → (cfgAt u va).isSome)
    (hupper : (cfgAt u (1#64 <<< 55)).isSome)
    (hwalk : WalkAllRamOn ram u)
    (hpages : PagesAllRamOn ram u)
    (hrdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (he0pd : IsaWitness.Std.Cycle.EL0E0pd1 u.regs)
    (hrme : featureAt u.regs .FEAT_RME = false)
    (hpre : bigEndPre u.regs)
    (hnv2 : featureAt u.regs .FEAT_NV2 = false)
    (hhost : IsaWitness.Std.SimdAccess.hostAt u.regs = true)
    (he0e : _get_SCTLRType_E0E (Register.SCTLR_EL2.get u.regs) = 0#1) :
    DataMemoryBacked u :=
  (CertiFFI.Card.Bridge.Cycle.Gb10Memory.ofLinuxMapAll inside present hlow hupper hwalk hpages hrdd he0pd hrme
    hpre hnv2 hhost he0e).backed

/-- Any byte in the last captured System RAM interval is in the GB10 domain. -/
theorem gb10Ram_of_last_interval {x : Nat}
    (h : 0x323800000 ≤ x ∧ x ≤ 0x207df6ffff) : Gb10Ram.InRam x :=
  ⟨(0x323800000, 0x207df6ffff), by decide, h⟩

/-! ### Negative controls -/

/-- Negative control (`M-MEMCOVER-GB10`): GIC, UART, inter-range gaps, and addresses `≥ 2 ^ 38`
are excluded from `Gb10Ram.InRam`. -/
theorem neg_gb10_excluded_addresses :
    ¬ Gb10Ram.InRam (0x2c00 <<< 16) ∧
    ¬ Gb10Ram.InRam (0x3c00 <<< 16) ∧
    ¬ Gb10Ram.InRam (0x86560 * 4096) ∧
    ¬ Gb10Ram.InRam (2 ^ 38) :=
  ⟨Gb10Ram.not_gic, Gb10Ram.not_uart, Gb10Ram.not_gap, Gb10Ram.not_high⟩

/-- Negative control (`M-MEMCOVER`): an absent byte in `ram` refutes both `ModelRam u ram`
and `Gb10Memory u ram table`. -/
theorem neg_gb10_absent_byte {a : Nat} (member : ram a) (missing : a ∉ u.mem) :
    ¬ ModelRam u ram ∧ ¬ Gb10Memory u ram table :=
  ⟨ModelRamFrame.absent member missing,
   fun h => ModelRamFrame.absent member missing h.model⟩

/-- Positive boundary witness: the lowest and highest captured GB10 RAM bytes lie in
`Gb10Ram.InRam` and satisfy `OrdinaryPa`. -/
theorem gb10_ram_endpoints_ordinary :
    Gb10Ram.InRam 0x80080000 ∧ Gb10Ram.InRam 0x207df6ffff ∧
    OrdinaryPa 0x80080000 ∧ OrdinaryPa 0x207df6ffff :=
  ⟨Gb10Ram.first, Gb10Ram.last,
   ⟨Gb10Ram.first.notDevice, Gb10Ram.first.small⟩,
   ⟨Gb10Ram.last.notDevice, Gb10Ram.last.small⟩⟩

end CertiFFI.Card.Bridge.Cycle
end
