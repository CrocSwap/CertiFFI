/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Cycle.MemoryCover
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Joint

/-! Program-level D2921 consumer for the three entry cards (`LessThanBit`, `IsCanonical`, `CT0`):
- Discharges `pages.disj` (`DataMemoryBacked.tablesProtected`) directly from `CardEntryS.rdd`
  (`D-READDESCDISJ`) with zero new premises.
- Discharges low-half `cfgAt` totality from `CardEntryS.cfg0` (with low-half entry PC) and
  upper-half `walk`/`pages`/`disj` vacuity from `CardEntryS.os.software.e0pd1` +
  `CardEntryS.chip.nonSecure.1` (`FEAT_RME = false`) with zero new premises.
- Discharges `little` (`∀ k, runVal (BigEndian k) (seeReset s) = some false`) from `CardEntryS`
  (using `chip`, `run`, `featOff.1`) plus VHE `hostAt` and the 1-bit `SCTLR_EL2.E0E = 0` control.
- Exhibits concrete entry-card non-vacuity on `entryAccessWitness` and `iscEntryAccessWitness`. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State featureAt)
open IsaWitness.Std.Cycle (seeReset pageBase)
open IsaWitness.Std.Translate (Cfg Access Alt Attrs cfgAt translate memOf runVal)
open IsaWitness.Std.LdstKit.BigEnd (bigEndPre)
open ArmFull ArmFull.Functions
open CertiFFI.Card.Bridge.Cycle.MemoryCover
open CertiFFI.Programs.Signer.Function.Card.IsCanonical (IscE)
open CertiFFI.Programs.Signer.Spec.Secp256k1 (Scalar)
set_option autoImplicit false
set_option maxRecDepth 40000

/-! ### 1. `pages.disj` (`tablesProtected`) with zero new premises -/

/-- **`pages.disj` (`tablesProtected`)** for `LessThanBit` from `CardEntryS.rdd` alone. -/
theorem XL.tablesProtected {r : LaunchRecord} {e : LArgs} {k : LinuxK} {s : State}
    (x : XL r e k s) :
    ∀ (va : BitVec 64) c, cfgAt (seeReset s) va = some c →
    ∀ a : Access, a.fetch = false → a.write = true →
    ∀ alt ∈ (translate c (memOf (seeReset s)) a va).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
    ∀ (va' : BitVec 64) c', cfgAt (seeReset s) va' = some c' →
    ∀ a' : Access,
    ∀ d ∈ (translate c' (memOf (seeReset s)) a' va').reads,
      pageBase (d + 7) ≠ pageBase pa ∧ pageBase d ≠ pageBase pa :=
  tablesProtected_of_readDescDisjoint x.system.rdd

/-- **`pages.disj` (`tablesProtected`)** for `IsCanonical` from `EntryS.rdd` alone. -/
theorem XI.tablesProtected {r : LaunchRecord} {e : IscE Scalar} {k : LinuxK} {s : State}
    (x : XI r e k s) :
    ∀ (va : BitVec 64) c, cfgAt (seeReset s) va = some c →
    ∀ a : Access, a.fetch = false → a.write = true →
    ∀ alt ∈ (translate c (memOf (seeReset s)) a va).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
    ∀ (va' : BitVec 64) c', cfgAt (seeReset s) va' = some c' →
    ∀ a' : Access,
    ∀ d ∈ (translate c' (memOf (seeReset s)) a' va').reads,
      pageBase (d + 7) ≠ pageBase pa ∧ pageBase d ≠ pageBase pa :=
  tablesProtected_of_readDescDisjoint x.system.1.1.rdd

/-- **`pages.disj` (`tablesProtected`)** for both sides of `CT0` from `CardEntryS.rdd` alone. -/
theorem CT0X.tablesProtected {r : LaunchRecord} {k₁ k₂ : LinuxK} {s₁ s₂ : State}
    {e₁ e₂ : LArgs} (X : CT0.CT0X r k₁ k₂ s₁ s₂ e₁ e₂) :
    (∀ (va : BitVec 64) c, cfgAt (seeReset s₁) va = some c →
      ∀ a : Access, a.fetch = false → a.write = true →
      ∀ alt ∈ (translate c (memOf (seeReset s₁)) a va).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
      ∀ (va' : BitVec 64) c', cfgAt (seeReset s₁) va' = some c' →
      ∀ a' : Access,
      ∀ d ∈ (translate c' (memOf (seeReset s₁)) a' va').reads,
        pageBase (d + 7) ≠ pageBase pa ∧ pageBase d ≠ pageBase pa) ∧
    (∀ (va : BitVec 64) c, cfgAt (seeReset s₂) va = some c →
      ∀ a : Access, a.fetch = false → a.write = true →
      ∀ alt ∈ (translate c (memOf (seeReset s₂)) a va).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
      ∀ (va' : BitVec 64) c', cfgAt (seeReset s₂) va' = some c' →
      ∀ a' : Access,
      ∀ d ∈ (translate c' (memOf (seeReset s₂)) a' va').reads,
        pageBase (d + 7) ≠ pageBase pa ∧ pageBase d ≠ pageBase pa) :=
  ⟨X.left.1.tablesProtected, X.right.1.tablesProtected⟩

/-! ### 2. `total` low-half + `e0pd1` upper-half vacuity with zero new premises -/

/-- Low-half `cfgAt` totality for `LessThanBit` from `CardEntryS.cfg0` (when entry PC is low-half). -/
theorem XL.cfgAt_low_isSome {r : LaunchRecord} {e : LArgs} {k : LinuxK} {s : State}
    (x : XL r e k s) (hpcLow : (seeReset s).regs._PC.getLsbD 55 = false) :
    ∀ va : BitVec 64, va.getLsbD 55 = false → (cfgAt (seeReset s) va).isSome := by
  obtain ⟨_, _, _, hscope, _⟩ := x.system.cfg0
  exact CertiFFI.Card.Bridge.Cycle.MemoryCover.cfgAt_low_isSome hscope.cfg hpcLow

/-- Low-half `cfgAt` totality for `IsCanonical` from `EntryS.cfg0` (when entry PC is low-half). -/
theorem XI.cfgAt_low_isSome {r : LaunchRecord} {e : IscE Scalar} {k : LinuxK} {s : State}
    (x : XI r e k s) (hpcLow : (seeReset s).regs._PC.getLsbD 55 = false) :
    ∀ va : BitVec 64, va.getLsbD 55 = false → (cfgAt (seeReset s) va).isSome := by
  obtain ⟨_, _, _, hscope, _⟩ := x.system.1.1.cfg0
  exact CertiFFI.Card.Bridge.Cycle.MemoryCover.cfgAt_low_isSome hscope.cfg hpcLow

/-- Upper-half `walk` and `pages` vacuity for `LessThanBit` directly from `os.software.e0pd1` and
`chip.nonSecure.1` (`FEAT_RME = false`), with zero extra hypotheses. -/
theorem XL.upper_vacuous {r : LaunchRecord} {e : LArgs} {k : LinuxK} {s : State}
    (x : XL r e k s) {va : BitVec 64} {c : Cfg} (hc : cfgAt (seeReset s) va = some c)
    (hup : va.getLsbD 55 = true) (a : Access) :
    (translate c (memOf (seeReset s)) a va).reads = [] ∧
    (∀ alt ∈ (translate c (memOf (seeReset s)) a va).alts,
      ∀ pa attrs nG gp, alt.outcome ≠ .ok pa attrs nG gp) := by
  have he0pd := upper_e0pd hc hup x.system.chip.nonSecure.1 x.system.os.software.e0pd1
  exact ⟨upper_walk_empty c _ a va he0pd, upper_alts_fault c _ a va he0pd⟩

/-- Upper-half `walk` and `pages` vacuity for `IsCanonical` directly from `os.software.e0pd1` and
`chip.nonSecure.1` (`FEAT_RME = false`), with zero extra hypotheses. -/
theorem XI.upper_vacuous {r : LaunchRecord} {e : IscE Scalar} {k : LinuxK} {s : State}
    (x : XI r e k s) {va : BitVec 64} {c : Cfg} (hc : cfgAt (seeReset s) va = some c)
    (hup : va.getLsbD 55 = true) (a : Access) :
    (translate c (memOf (seeReset s)) a va).reads = [] ∧
    (∀ alt ∈ (translate c (memOf (seeReset s)) a va).alts,
      ∀ pa attrs nG gp, alt.outcome ≠ .ok pa attrs nG gp) := by
  have he0pd := upper_e0pd hc hup x.system.1.1.chip.nonSecure.1 x.system.1.1.os.software.e0pd1
  exact ⟨upper_walk_empty c _ a va he0pd, upper_alts_fault c _ a va he0pd⟩

/-- Upper-half vacuity for both sides of `CT0` with zero extra hypotheses. -/
theorem CT0X.upper_vacuous {r : LaunchRecord} {k₁ k₂ : LinuxK} {s₁ s₂ : State}
    {e₁ e₂ : LArgs} (X : CT0.CT0X r k₁ k₂ s₁ s₂ e₁ e₂) :
    (∀ va c, cfgAt (seeReset s₁) va = some c → va.getLsbD 55 = true → ∀ a : Access,
      (translate c (memOf (seeReset s₁)) a va).reads = [] ∧
      (∀ alt ∈ (translate c (memOf (seeReset s₁)) a va).alts,
        ∀ pa attrs nG gp, alt.outcome ≠ .ok pa attrs nG gp)) ∧
    (∀ va c, cfgAt (seeReset s₂) va = some c → va.getLsbD 55 = true → ∀ a : Access,
      (translate c (memOf (seeReset s₂)) a va).reads = [] ∧
      (∀ alt ∈ (translate c (memOf (seeReset s₂)) a va).alts,
        ∀ pa attrs nG gp, alt.outcome ≠ .ok pa attrs nG gp)) :=
  ⟨fun _ _ hc hup a => X.left.1.upper_vacuous hc hup a,
   fun _ _ hc hup a => X.right.1.upper_vacuous hc hup a⟩

/-! ### 3. `little` (`BigEndian k = some false`) from entry premises + VHE + 1-bit `E0E = 0` -/

/-- **`little`** for `LessThanBit` from `CardEntryS` (`chip`, `run`, `featOff.1`) + VHE `hostAt`
+ 1-bit `SCTLR_EL2.E0E = 0`. -/
theorem XL.littleEndian {r : LaunchRecord} {e : LArgs} {k : LinuxK} {s : State}
    (x : XL r e k s) (hhost : IsaWitness.Std.SimdAccess.hostAt (seeReset s).regs = true)
    (he0e : _get_SCTLRType_E0E (Register.SCTLR_EL2.get (seeReset s).regs) = 0#1) :
    ∀ k : AccessType, runVal (BigEndian k) (seeReset s) = some false :=
  littleEndian_of_vhe_e0e
    ⟨x.system.run.el0, x.system.run.aarch64, x.system.chip.noAArch32Above, x.system.chip.aa64el0⟩
    x.system.featOff.1 hhost he0e

/-- **`little`** for `IsCanonical` from `EntryS` + `FEAT_NV2 = false` + VHE `hostAt` + 1-bit
`SCTLR_EL2.E0E = 0`. -/
theorem XI.littleEndian {r : LaunchRecord} {e : IscE Scalar} {k : LinuxK} {s : State}
    (x : XI r e k s) (hnv2 : featureAt (seeReset s).regs .FEAT_NV2 = false)
    (hhost : IsaWitness.Std.SimdAccess.hostAt (seeReset s).regs = true)
    (he0e : _get_SCTLRType_E0E (Register.SCTLR_EL2.get (seeReset s).regs) = 0#1) :
    ∀ k : AccessType, runVal (BigEndian k) (seeReset s) = some false :=
  littleEndian_of_vhe_e0e
    ⟨x.system.1.1.run.el0, x.system.1.1.run.aarch64,
     x.system.1.1.chip.noAArch32Above, x.system.1.1.chip.aa64el0⟩
    hnv2 hhost he0e

/-! ### 4. Concrete entry-card non-vacuity -/

/-- Concrete entry-card non-vacuity (`LessThanBit`): `tablesProtected` and upper-half vacuity are
jointly inhabited at the concrete comparator entry witness. -/
theorem ltbMemoryCoverWitness :
    ∃ r e k s, XL r e k s ∧
      (∀ (va : BitVec 64) c, cfgAt (seeReset s) va = some c →
        ∀ a : Access, a.fetch = false → a.write = true →
        ∀ alt ∈ (translate c (memOf (seeReset s)) a va).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
        ∀ (va' : BitVec 64) c', cfgAt (seeReset s) va' = some c' →
        ∀ a' : Access,
        ∀ d ∈ (translate c' (memOf (seeReset s)) a' va').reads,
          pageBase (d + 7) ≠ pageBase pa ∧ pageBase d ≠ pageBase pa) ∧
      (∀ va c, cfgAt (seeReset s) va = some c → va.getLsbD 55 = true → ∀ a : Access,
        (translate c (memOf (seeReset s)) a va).reads = [] ∧
        (∀ alt ∈ (translate c (memOf (seeReset s)) a va).alts,
          ∀ pa attrs nG gp, alt.outcome ≠ .ok pa attrs nG gp)) := by
  obtain ⟨r, e, k, s, x, _, _⟩ := entryAccessWitness
  exact ⟨r, e, k, s, x, x.tablesProtected, fun _ _ hc hup a => x.upper_vacuous hc hup a⟩

/-- Concrete entry-card non-vacuity (`IsCanonical`): `tablesProtected` and upper-half vacuity are
jointly inhabited at the concrete canonical entry witness. -/
theorem iscMemoryCoverWitness :
    ∃ r e k s, XI r e k s ∧
      (∀ (va : BitVec 64) c, cfgAt (seeReset s) va = some c →
        ∀ a : Access, a.fetch = false → a.write = true →
        ∀ alt ∈ (translate c (memOf (seeReset s)) a va).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
        ∀ (va' : BitVec 64) c', cfgAt (seeReset s) va' = some c' →
        ∀ a' : Access,
        ∀ d ∈ (translate c' (memOf (seeReset s)) a' va').reads,
          pageBase (d + 7) ≠ pageBase pa ∧ pageBase d ≠ pageBase pa) ∧
      (∀ va c, cfgAt (seeReset s) va = some c → va.getLsbD 55 = true → ∀ a : Access,
        (translate c (memOf (seeReset s)) a va).reads = [] ∧
        (∀ alt ∈ (translate c (memOf (seeReset s)) a va).alts,
          ∀ pa attrs nG gp, alt.outcome ≠ .ok pa attrs nG gp)) := by
  obtain ⟨r, e, k, s, x, _, _⟩ := Canonical.iscEntryAccessWitness
  exact ⟨r, e, k, s, x, x.tablesProtected, fun _ _ hc hup a => x.upper_vacuous hc hup a⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
