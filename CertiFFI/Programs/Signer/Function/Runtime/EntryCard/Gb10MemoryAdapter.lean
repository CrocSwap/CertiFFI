/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Cycle.Gb10Memory
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.MemoryCoverAdapter

/-! Program-level D2921/D2930 `Gb10Memory` consumer for `LessThanBit`, `IsCanonical`, and `CT0`.
Combines each entry card's existing system premises (`rdd`, `os.software.e0pd1`, `chip`, `run`,
`featOff.1`, low-half `cfg0`) with the Doug-approved D2930 deployment predicates (`WalkAllRamOn`,
`PagesAllRamOn`) and `M-MEMCOVER`/`M-MEMCOVER-GB10` (`inside`, `present`) to construct
`Gb10Memory`, `ModelRam`, and `DataMemoryBacked` at `seeReset s`. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open ArmFull ArmFull.Functions
open OSWitness.Linux (LinuxK)
open OSWitness.Deploy.LinuxMapAll (WalkAllRamOn PagesAllRamOn OrdinaryPa)
open IsaWitness.Std (State featureAt)
open IsaWitness.Std.Cycle (ModelRam DataMemoryBacked seeReset)
open IsaWitness.Std.Translate (cfgAt)
open IsaWitness.Release.Export
open CertiFFI.Card.Bridge.Cycle
open CertiFFI.Programs.Signer.Function.Card.IsCanonical (IscE)
open CertiFFI.Programs.Signer.Spec.Secp256k1 (Scalar)
set_option autoImplicit false

/-- `LessThanBit` entry card (`XL`) + D2930 low-half `WalkAllRamOn` / `PagesAllRamOn` + GB10 RAM
presence/containment + VHE `E0E = 0` + upper `cfgAt` -> `Gb10Memory` and `DataMemoryBacked`. -/
theorem XL.gb10Memory {r : LaunchRecord} {e : LArgs} {k : LinuxK} {s : State} {ram : Nat → Prop}
    (x : XL r e k s)
    (inside : ∀ a, ram a → Gb10Ram.InRam a)
    (present : ∀ a, ram a → a ∈ (seeReset s).mem)
    (hpcLow : (seeReset s).regs._PC.getLsbD 55 = false)
    (hupper : (cfgAt (seeReset s) (1#64 <<< 55)).isSome)
    (hwalk : WalkAllRamOn ram (seeReset s))
    (hpages : PagesAllRamOn ram (seeReset s))
    (hhost : IsaWitness.Std.SimdAccess.hostAt (seeReset s).regs = true)
    (he0e : _get_SCTLRType_E0E (Register.SCTLR_EL2.get (seeReset s).regs) = 0#1) :
    Gb10Memory (seeReset s) ram (WalkTablePage (seeReset s)) :=
  Gb10Memory.ofLinuxMapAll inside present (x.cfgAt_low_isSome hpcLow) hupper
    hwalk hpages x.system.rdd x.system.os.software.e0pd1 x.system.chip.nonSecure.1
    ⟨x.system.run.el0, x.system.run.aarch64, x.system.chip.noAArch32Above, x.system.chip.aa64el0⟩
    x.system.featOff.1 hhost he0e

theorem XL.dataMemoryBacked_of_gb10 {r : LaunchRecord} {e : LArgs} {k : LinuxK} {s : State}
    {ram : Nat → Prop} (x : XL r e k s)
    (inside : ∀ a, ram a → Gb10Ram.InRam a)
    (present : ∀ a, ram a → a ∈ (seeReset s).mem)
    (hpcLow : (seeReset s).regs._PC.getLsbD 55 = false)
    (hupper : (cfgAt (seeReset s) (1#64 <<< 55)).isSome)
    (hwalk : WalkAllRamOn ram (seeReset s))
    (hpages : PagesAllRamOn ram (seeReset s))
    (hhost : IsaWitness.Std.SimdAccess.hostAt (seeReset s).regs = true)
    (he0e : _get_SCTLRType_E0E (Register.SCTLR_EL2.get (seeReset s).regs) = 0#1) :
    DataMemoryBacked (seeReset s) :=
  (x.gb10Memory inside present hpcLow hupper hwalk hpages hhost he0e).backed

/-- `IsCanonical` entry card (`XI`) + D2930 low-half `WalkAllRamOn` / `PagesAllRamOn` + GB10 RAM
presence/containment + VHE `E0E = 0` + upper `cfgAt` -> `Gb10Memory` and `DataMemoryBacked`. -/
theorem XI.gb10Memory {r : LaunchRecord} {e : IscE Scalar} {k : LinuxK} {s : State}
    {ram : Nat → Prop} (x : XI r e k s)
    (inside : ∀ a, ram a → Gb10Ram.InRam a)
    (present : ∀ a, ram a → a ∈ (seeReset s).mem)
    (hpcLow : (seeReset s).regs._PC.getLsbD 55 = false)
    (hupper : (cfgAt (seeReset s) (1#64 <<< 55)).isSome)
    (hwalk : WalkAllRamOn ram (seeReset s))
    (hpages : PagesAllRamOn ram (seeReset s))
    (hhost : IsaWitness.Std.SimdAccess.hostAt (seeReset s).regs = true)
    (he0e : _get_SCTLRType_E0E (Register.SCTLR_EL2.get (seeReset s).regs) = 0#1) :
    Gb10Memory (seeReset s) ram (WalkTablePage (seeReset s)) :=
  Gb10Memory.ofLinuxMapAll inside present (x.cfgAt_low_isSome hpcLow) hupper
    hwalk hpages x.system.1.1.rdd x.system.1.1.os.software.e0pd1 x.system.1.1.chip.nonSecure.1
    ⟨x.system.1.1.run.el0, x.system.1.1.run.aarch64, x.system.1.1.chip.noAArch32Above,
     x.system.1.1.chip.aa64el0⟩
    x.system.1.1.os.syncCfg.2.2 hhost he0e

theorem XI.dataMemoryBacked_of_gb10 {r : LaunchRecord} {e : IscE Scalar} {k : LinuxK} {s : State}
    {ram : Nat → Prop} (x : XI r e k s)
    (inside : ∀ a, ram a → Gb10Ram.InRam a)
    (present : ∀ a, ram a → a ∈ (seeReset s).mem)
    (hpcLow : (seeReset s).regs._PC.getLsbD 55 = false)
    (hupper : (cfgAt (seeReset s) (1#64 <<< 55)).isSome)
    (hwalk : WalkAllRamOn ram (seeReset s))
    (hpages : PagesAllRamOn ram (seeReset s))
    (hhost : IsaWitness.Std.SimdAccess.hostAt (seeReset s).regs = true)
    (he0e : _get_SCTLRType_E0E (Register.SCTLR_EL2.get (seeReset s).regs) = 0#1) :
    DataMemoryBacked (seeReset s) :=
  (x.gb10Memory inside present hpcLow hupper hwalk hpages hhost he0e).backed

/-- `CT0` paired entry card (`CT0X`) -> `Gb10Memory` and `DataMemoryBacked` on both sides. -/
theorem CT0X.gb10Memory {r : LaunchRecord} {k₁ k₂ : LinuxK} {s₁ s₂ : State} {e₁ e₂ : LArgs}
    {ram₁ ram₂ : Nat → Prop} (X : CT0.CT0X r k₁ k₂ s₁ s₂ e₁ e₂)
    (inside₁ : ∀ a, ram₁ a → Gb10Ram.InRam a)
    (present₁ : ∀ a, ram₁ a → a ∈ (seeReset s₁).mem)
    (hpcLow₁ : (seeReset s₁).regs._PC.getLsbD 55 = false)
    (hupper₁ : (cfgAt (seeReset s₁) (1#64 <<< 55)).isSome)
    (hwalk₁ : WalkAllRamOn ram₁ (seeReset s₁))
    (hpages₁ : PagesAllRamOn ram₁ (seeReset s₁))
    (hhost₁ : IsaWitness.Std.SimdAccess.hostAt (seeReset s₁).regs = true)
    (he0e₁ : _get_SCTLRType_E0E (Register.SCTLR_EL2.get (seeReset s₁).regs) = 0#1)
    (inside₂ : ∀ a, ram₂ a → Gb10Ram.InRam a)
    (present₂ : ∀ a, ram₂ a → a ∈ (seeReset s₂).mem)
    (hpcLow₂ : (seeReset s₂).regs._PC.getLsbD 55 = false)
    (hupper₂ : (cfgAt (seeReset s₂) (1#64 <<< 55)).isSome)
    (hwalk₂ : WalkAllRamOn ram₂ (seeReset s₂))
    (hpages₂ : PagesAllRamOn ram₂ (seeReset s₂))
    (hhost₂ : IsaWitness.Std.SimdAccess.hostAt (seeReset s₂).regs = true)
    (he0e₂ : _get_SCTLRType_E0E (Register.SCTLR_EL2.get (seeReset s₂).regs) = 0#1) :
    Gb10Memory (seeReset s₁) ram₁ (WalkTablePage (seeReset s₁)) ∧
    Gb10Memory (seeReset s₂) ram₂ (WalkTablePage (seeReset s₂)) :=
  ⟨X.left.1.gb10Memory inside₁ present₁ hpcLow₁ hupper₁ hwalk₁ hpages₁ hhost₁ he0e₁,
   X.right.1.gb10Memory inside₂ present₂ hpcLow₂ hupper₂ hwalk₂ hpages₂ hhost₂ he0e₂⟩

/-- Non-vacuity of the `Gb10Ram` domain + `ModelRamFrame.ofGb10` on a concrete GB10 RAM byte
(`0x80080000`), alongside the concrete `entryAccessWitness` entry-card cover witnesses. -/
theorem gb10MemoryAdapter_nonvacuous :
    (∃ (s : State) (ram : Nat → Prop),
      (∀ a, ram a → Gb10Ram.InRam a) ∧ ModelRam s ram ∧ ram 0x80080000) ∧
    (∃ r e k s, XL r e k s ∧ IsaWitness.Std.Cycle.EL0E0pd1 (seeReset s).regs ∧
      featureAt (seeReset s).regs .FEAT_RME = false) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨r, e, k, s, x, _, _⟩ := entryAccessWitness
    let s' : State := { seeReset s with mem := (seeReset s).mem.insert 0x80080000 0#8 }
    let ram : Nat → Prop := fun a => a = 0x80080000
    have hinside : ∀ a, ram a → Gb10Ram.InRam a := fun a ha => ha ▸ Gb10Ram.first
    have hpres : ∀ a, ram a → a ∈ s'.mem := fun a ha => by
      subst ha; exact Std.ExtHashMap.mem_insert.mpr (.inl rfl)
    exact ⟨s', ram, hinside, IsaWitness.Release.Export.ModelRamFrame.ofGb10 hinside hpres, rfl⟩
  · obtain ⟨r, e, k, s, x, _, _⟩ := entryAccessWitness
    exact ⟨r, e, k, s, x, x.system.os.software.e0pd1, x.system.chip.nonSecure.1⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
