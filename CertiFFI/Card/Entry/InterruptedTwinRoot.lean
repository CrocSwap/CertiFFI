/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinPlaces
public import CertiFFI.Card.Entry.InterruptedTwinSettings

/-! When the real machine can reach one declared byte, no extra premise
about the root translation table is needed. If there is no such byte, it
suffices to put the root base in the configured output range. -/
open IsaWitness.Release.Export.Entry.Interrupted.TwinPlan (granule_ge inside start_aligned)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted.TwinPlan
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export KitMem
open ArmFull ArmFull.Functions
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

variable {s : State} {v : VA} {c : Cfg} {P : VA → Prop} {k : LinuxK}

theorem rootBits_le (g : Geometry c) : rootBits c ≤ granuleBits c.tgx := by
  obtain ⟨hi, _, bound⟩ := g.start
  have e : stride c.tgx * (4 - c.startLevel) =
      (3 - c.startLevel) * stride c.tgx + stride c.tgx := by
    rw [show 4 - c.startLevel = 3 - c.startLevel + 1 by omega, Nat.mul_succ, Nat.mul_comm]
  have b := granule_ge (c := c)
  unfold rootBits
  unfold stride at *
  omega

/-- An aligned block starting below a multiple of its size fits in that limit. -/
private theorem blockEnd {base size limit : Nat} (al : base % size = 0)
    (div : size ∣ limit) (lt : base < limit) : base + size ≤ limit := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero al
  obtain ⟨n, rfl⟩ := div
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left lt)

/-- GB10 has no FEAT_LPA. The root base therefore uses only the low
48 bits of TTBR, regardless of the configured output size. -/
theorem rootBase_lt (e : Entry P k s) (cfg : cfgAt s v = some c) :
    c.tableBase0 < 2 ^ 48 := by
  obtain ⟨i, core⟩ := e.core
  have no := core.2.2 .FEAT_LPA false (by unfold IsaWitness.Chip.GB10.core; split <;> rfl)
  obtain ⟨wp, facts⟩ := Arch.ArchFacts.Translate.Internal.Facts.Facts.cfgAt_facts
    (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) cfg
  have lpa : c.lpa = false := by
    have lp : some (featureAt s.regs .FEAT_LPA) = some c.lpa := facts.lpa
    exact (Option.some.inj lp).symm.trans no
  simp only [Cfg.tableBase0, lpa, Bool.false_and, Bool.false_eq_true, ite_false,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  apply Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _)
  unfold field
  omega

theorem sameDevice {j : Nat} (g : Geometry c) (lt : j < 2 ^ rootBits c) :
    isMMIO (c.tableBase0 + j) = isMMIO c.tableBase0 := by
  have bits : rootBits c ≤ 16 := Nat.le_trans (rootBits_le g) (by cases c.tgx <;> decide)
  have dvd : 2 ^ rootBits c ∣ (c.tableBase0 / 65536 + 1) * 65536 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 bits) (Nat.dvd_mul_left _ _)
  have bound := blockEnd (start_aligned c) dvd (by omega)
  change c.tableBase0 + 2 ^ rootBits c ≤ _ at bound
  have e : (c.tableBase0 + j) / 65536 = c.tableBase0 / 65536 := by omega
  simp only [isMMIO, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 16 = 65536 by decide, e]

/-- Zero selects the first slot. Even if this slot faults, it is a read
of the table base. -/
private theorem firstRead {m : Translate.PhysMem} (enabled : Enabled c)
    (out : c.tableBase0 < 2 ^ c.oaBits) :
    c.tableBase0 ∈ (translate c m ⟨false, true, false, true⟩ 0).reads := by
  have ok : c.vaOutOfRange ⟨false, true, false, true⟩ 0 = false := by
    simp [Cfg.vaOutOfRange, upperHalf, field]
  have start : c.descAddr c.startLevel c.tableBase0 0 = c.tableBase0 := by
    simp [Cfg.descAddr, field]
  rw [Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_reads
    (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) _ _ _ _
    (by simp only [enabled.1, enabled.2.1, ok]; decide)]
  rw [Cfg.walkFrom]
  simp only [start, inside out, Bool.false_eq_true, ite_false, List.mem_cons, true_or]

/-- Only the base needs a range check. Backing of the real table walks
rules out either model device throughout the aligned root. -/
theorem startTableOfBase (e : Entry P k s) (cfg : cfgAt s 0 = some c)
    (enabled : Enabled c) (out : c.tableBase0 < 2 ^ c.oaBits) : StartTable c := by
  have g := geometry cfg
  have wf := Arch.Export.CardArch.cfgAt_wf cfg
  have bits := rootBits_le g
  have small : rootBits c ≤ 48 := Nat.le_trans bits (by cases c.tgx <;> decide)
  have got : cfgAt (resetSeeV42 s) 0 = some c := ((WalkFrame.reset s).cfg 0).trans cfg
  have ram := e.os.dataBacked.walkBacked 0 c got ⟨false, true, false, true⟩ rfl
    _ (firstRead enabled out) 0 (by decide)
  refine ⟨blockEnd (start_aligned c) (Nat.pow_dvd_pow 2 small) (rootBase_lt e cfg),
    blockEnd (start_aligned c) (Nat.pow_dvd_pow 2 (Nat.le_trans bits wf.2.2)) out, ?_⟩
  intro j lt
  rw [sameDevice g lt]
  exact ram.2

/-- The exact register tests for the three construction premises, even
when no user translation succeeds in the real start. -/
theorem settings_iff (e : Entry P k s) (cfg : cfgAt s 0 = some c) :
    (Geometry c ∧ StartTable c ∧ ∃ kind < 8, Open c kind) ↔
      Enabled c ∧ c.tableBase0 < 2 ^ c.oaBits := by
  constructor
  · rintro ⟨_, st, settings⟩
    have := st.out
    have := Nat.two_pow_pos (rootBits c)
    exact ⟨(enabled_iff cfg).mpr settings, by omega⟩
  · rintro ⟨enabled, out⟩
    exact ⟨geometry cfg, startTableOfBase e cfg enabled out, (enabled_iff cfg).mp enabled⟩

/-- Every real lower-half translation sees the same configuration. -/
theorem lowConfig (cfg : cfgAt s v = some c) (low : v.getLsbD 55 = false)
    (u : VA) (lo : u.getLsbD 55 = false) : cfgAt s u = some c :=
  (Arch.S3Straddle.Facts.cfgAt_sameVARange (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch)
    s v u (lo.trans low.symm)).trans cfg

theorem lower (e : Entry P k s) : ∃ c, cfgAt s 0 = some c := by
  have all := e.os.dataBacked.cfg 0
  change (cfgAt (resetSeeV42 s) 0).isSome = true at all
  rw [(WalkFrame.reset s).cfg 0] at all
  exact Option.isSome_iff_exists.mp all

/-- If the first descriptor address were outside the output range, both
the read and the fetch used by userMap would fail before the first read. -/
theorem baseOfMap (e : Entry P k s) (cfg : cfgAt s v = some c)
    {m : MapEntry} (got : userMap s v = some m) : c.tableBase0 < 2 ^ c.oaBits := by
  apply Classical.byContradiction
  intro no
  have narrow : c.oaBits < 48 := by
    apply Nat.lt_of_not_le
    exact fun ge => no (Nat.lt_of_lt_of_le (rootBase_lt e cfg) (Nat.pow_le_pow_right (by decide) ge))
  have g := geometry cfg
  have start := g.start
  have ix : TwinWalk.slot c c.startLevel v = TwinKeys.slotOf c c.startLevel (TwinKeys.pageNo c v) := by
    simp only [TwinWalk.slot, beq_self_eq_true, ite_true]
    exact TwinKeys.index_start start.1 start.2.1 start.2.2
  have fit : TwinWalk.slot c c.startLevel v * 8 < 2 ^ rootBits c := by
    rw [ix]
    have := (g.used c.startLevel v).2 rfl
    omega
  have addr := TwinWalk.descAddr_eq (n := rootBits c) (start_aligned c) fit
  have bad : c.oaOutOfRange (c.descAddr c.startLevel c.tableBase0 v) = true := by
    have le : 2 ^ c.oaBits ≤ c.descAddr c.startLevel c.tableBase0 v := by rw [addr]; omega
    have pos := Nat.div_pos le (Nat.two_pow_pos _)
    simp [Cfg.oaOutOfRange, show c.oaBits < 56 by omega, Nat.shiftRight_eq_div_pow, Nat.ne_of_gt pos]
  have fail (a : Translate.Access) : okAttrs (translate c (memOf s) a v) = none := by
    unfold translate
    split
    · rfl
    · rw [Cfg.walkFrom]
      simp only [bad, ite_true]
      rfl
  simp [userMap, readTranslation, fetchTranslation, UserTranslation.readTranslation,
    UserTranslation.fetchTranslation, cfg, Option.filter, fail] at got

/-- One declared, translated lower-half byte suffices for every translation
setting and for the real root table. The byte need not be the entry PC. -/
theorem settingsOfByte {p : Nat} (e : Entry P k s) (cfg : cfgAt s v = some c)
    (low : v.getLsbD 55 = false) (hv : TagClosed P v) (tr : EntryY.translated s v p) :
    Geometry c ∧ StartTable c ∧ ∃ kind < 8, Open c kind := by
  obtain ⟨_, _, _, got, _, normal⟩ := e.access.ram v p hv tr
  have enabled := enabledOfMap cfg got normal
  have zero := lowConfig cfg low 0 (by decide)
  exact ⟨geometry cfg, startTableOfBase e zero enabled (baseOfMap e cfg got),
    (enabled_iff cfg).mp enabled⟩

end CertiFFI.Card.Entry.Interrupted.TwinPlan
end
