/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinJoin
public import CertiFFI.Card.Entry.InterruptedTwinStart

/-! Translation settings for the lower half. The bounds on TxSZ are checked
by cfgAt itself. A single successful read of declared memory supplies a normal
MAIR slot and witnesses that walks and EL0 access are enabled. -/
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

private theorem maxRun (s : State) (tg : TGx) :
    runVal (AArch64_MaxTxSZ tg) s = some (if featureAt s.regs .FEAT_TTST then
      (match tg with | .TGx_4KB => 48 | .TGx_16KB => 48 | .TGx_64KB => 47) else 39) := by
  cases tg <;> rfl

private theorem minRun (s : State) (reg : ArmFull.Regime) (tg : TGx) :
    runVal (AArch64_S1MinTxSZ reg 0#1 0#1 tg) s =
      some (if featureAt s.regs .FEAT_LVA && tg == .TGx_64KB then 12 else 16) := by
  let small : ArmFull.SailM Int := do
    let lva ← IsFeatureImplemented .FEAT_LVA
    pure (if (lva && tg == .TGx_64KB) || false then 12 else 16)
  have result : AArch64_S1MinTxSZ reg 0#1 0#1 tg s =
      (if featureAt s.regs .FEAT_LVA3 && false then
         pure (if reg == .Regime_EL20 || (reg == .Regime_EL30 || reg == .Regime_EL10) then 9 else 8)
       else small) s := rfl
  have run : small s = .ok (if (featureAt s.regs .FEAT_LVA && tg == .TGx_64KB) || false then 12 else 16) s := rfl
  simp [runVal, result, run]

/-- A configuration admitted by the model needs from one to four walk
levels. In particular a 4 KiB walk here cannot have a 52-bit input size. -/
theorem sizes (cfg : cfgAt s v = some c) :
    granuleBits c.tgx < c.iaBits ∧
    c.iaBits - 1 - granuleBits c.tgx < stride c.tgx * 4 ∧ c.iaBits ≤ 52 := by
  obtain ⟨wp, f⟩ := Arch.ArchFacts.Translate.Internal.Facts.Facts.cfgAt_facts
    (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) cfg
  obtain ⟨mn, mx, lo, hi, x, y⟩ := f.txsz
  have zero := f.zero
  simp only [Bool.and_eq_true, beq_iff_eq] at zero
  rw [zero.1.1.1.1.1.1, zero.1.1.1.1.1.2, ← f.tgx, minRun] at lo
  rw [← f.tgx, maxRun] at hi
  rw [← f.txszEq] at x y
  cases lo
  cases hi
  unfold Cfg.iaBits stride
  have ne : (TGx.TGx_4KB == TGx.TGx_64KB) = false := by decide
  cases tg : c.tgx <;>
    cases tt : featureAt s.regs .FEAT_TTST <;>
    cases lv : featureAt s.regs .FEAT_LVA <;>
    simp [tg, tt, lv, ne, granuleBits] at x y ⊢ <;> (try split at x) <;> omega

theorem geometry (cfg : cfgAt s v = some c) : Geometry c :=
  ⟨(sizes cfg).1, (sizes cfg).2.1⟩

/-- The settings actually needed, with no byte required to be present. -/
def Enabled (c : Cfg) : Prop :=
  c.epd = false ∧ c.e0pd = false ∧
  ∃ kind < 8, (BitVec.ofNat 8 (field c.mair.toNat (8 * kind + 7) (8 * kind))).toNat >>> 4 ≠ 0

theorem enabled_iff (cfg : cfgAt s v = some c) :
    Enabled c ↔ ∃ kind < 8, Open c kind := by
  constructor
  · rintro ⟨on, user, kind, lt, ordinary⟩
    have bits := (sizes cfg).2.2
    exact ⟨kind, lt, on, user, by omega, ordinary⟩
  · rintro ⟨kind, lt, good⟩
    exact ⟨good.on, good.user, kind, lt, good.normal⟩

/-- Any successful alternative to normal memory witnesses a usable MAIR slot. -/
private theorem enabledOfAlt {m : Translate.PhysMem} {a : Translate.Access}
    {alt : Alt} {p : Nat} {attrs : Attrs} {n g : Bool}
    (mem : alt ∈ (translate c m a v).alts)
    (ok : alt.outcome = .ok p attrs n g) (normal : attrs.device = false) : Enabled c := by
  unfold translate at mem
  split at mem
  · simp only [List.mem_singleton] at mem
    subst alt
    cases ok
  rename_i valid
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at valid
  refine ⟨valid.1.1, valid.2, ?_⟩
  split at mem
  split at mem
  · simp only [List.mem_singleton] at mem
    subst alt
    cases ok
  rename_i reads level addr d t walk
  dsimp only at mem
  have attr : attrs = c.attrs a d.toNat := by
    split at mem
    · simp only [List.mem_flatMap, List.mem_map] at mem
      obtain ⟨_, _, _, _, rfl⟩ := mem
      cases ok
    split at mem
    · rw [List.mem_append] at mem
      rcases mem with fault | success
      · simp only [List.mem_flatMap, List.mem_map] at fault
        obtain ⟨_, _, _, _, rfl⟩ := fault
        cases ok
      · simp only [List.mem_singleton] at success
        subst alt
        cases ok
        rfl
    generalize perm : (if a.fetch then !(c.el0Perms t d.toNat).x else
      (a.read && !(c.el0Perms t d.toNat).r) || (a.write && !(c.el0Perms t d.toNat).w)) = denied at mem
    cases denied
    · simp only [Bool.false_eq_true, ite_false, List.mem_singleton] at mem
      subst alt
      cases ok
      rfl
    · simp only [ite_true, List.mem_flatMap, List.mem_map] at mem
      obtain ⟨_, _, _, _, rfl⟩ := mem
      cases ok
  rw [attr] at normal
  refine ⟨field d.toNat 4 2, Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
  exact (beq_eq_false_iff_ne.mp normal)

private theorem enabledOfAttrs {m : Translate.PhysMem} {a : Translate.Access}
    {p : Nat} {attrs : Attrs} (got : okAttrs (translate c m a v) = some (p, attrs))
    (normal : attrs.device = false) : Enabled c := by
  obtain ⟨n, g, u, alts⟩ := IsaWitness.Release.Export.Entry.Interrupted.TwinShape.attrs_inv got
  have mem : Alt.mk (.ok p attrs n g) u ∈ (translate c m a v).alts := by simp [alts]
  exact enabledOfAlt mem rfl normal

theorem enabledOfMap (cfg : cfgAt s v = some c) {e : MapEntry}
    (got : userMap s v = some e) (normal : e.attrs.device = false) : Enabled c := by
  unfold userMap at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at got
  obtain ⟨res, sel, ⟨p, attrs⟩, ok, eq⟩ := got
  cases eq
  have dev : attrs.device = false := normal
  unfold readTranslation fetchTranslation UserTranslation.readTranslation UserTranslation.fetchTranslation at sel
  simp only [cfg, Option.map_some, Option.filter] at sel
  split at sel <;> simp at sel <;> subst res <;> exact enabledOfAttrs ok dev

/-- One declared byte reached by read, write or fetch suffices. -/
theorem enabledOfTranslation {p : Nat} (cfg : cfgAt s v = some c)
    (e : Entry P k s) (hv : TagClosed P v) (tr : OSWitness.Standard.EntryY.translated s v p) :
    Enabled c := by
  obtain ⟨_, _, _, got, _, normal⟩ := e.access.ram v p hv tr
  exact enabledOfMap cfg got normal

end CertiFFI.Card.Entry.Interrupted.TwinPlan
end
