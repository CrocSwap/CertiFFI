/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePair
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Card.Rules.Release.TwoRun.TranslatePresDefs
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.TablesPres
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchPairHDE
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.PairReadScopeAF
import IsaWitness.ModelIface.Arch.Export.UserFetchDraw
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts

/-!
# `Release.TwoRun.TranslatePres`: generic translation & `FetchReady` keep across AF/DB updates

Add-only, generic preservation of stage-1 translation (`translate`, `okResult`, `fetchInstrGp`,
`TablesPublic`, `FetchReady`) across any sequence of hardware AF/DBM descriptor updates
(`FlagStep ee m₁ m₂`, closed under reflexivity, transitivity, and `applyUpdate` of any `translate`
alt).

Consumers:
* `CardMid` (`LimbPAs` + `FetchReady` kept across a user cycle),
* `btypenext` LDP read frame (the state invariant after a read's AF update),
* `tworun` fetch `hsinvF` (the state invariant after a fetch's AF update).

`FlagStep.bits` freezes every non-flag bit of all 8-byte-aligned memory words (not just
descriptors), so `FlagStep` models flag-only memory transitions; compose with a store-frame lemma
across user `STR` steps.
-/

open IsaWitness.Release.Export.FlagSteps (FlagStep rawMemOf)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Std.Regime
open PairReadScopeAF (readDesc_applyUpdate_ne isSome_applyUpdate_mono isSome_applyUpdate_iff)
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 8192

theorem flagStep_refl (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) :
    FlagStep ee m m :=
  ⟨fun _ h => h, fun _ _ _ _ _ _ => rfl, fun _ _ h => h, fun _ _ h => h,
   fun _ _ h => absurd rfl h,
   fun _ _ h => h.elim (fun h1 => absurd rfl h1) (fun h2 => absurd rfl h2)⟩

theorem afOnlyFlagStep_refl (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) :
    AFOnlyFlagStep ee m m :=
  ⟨flagStep_refl ee m, fun _ _ => rfl⟩

theorem flagStep_trans {ee : Bool} {m₁ m₂ m₃ : Std.ExtHashMap Nat (BitVec 8)}
    (h₁ : FlagStep ee m₁ m₂) (h₂ : FlagStep ee m₂ m₃) : FlagStep ee m₁ m₃ := by
  refine ⟨fun a h => h₂.dom a (h₁.dom a h),
    fun a ha k hk h7 h10 => (h₂.bits a ha k hk h7 h10).trans (h₁.bits a ha k hk h7 h10),
    fun a ha h => h₂.afMono a ha (h₁.afMono a ha h),
    fun a ha h => h₂.dbMono a ha (h₁.dbMono a ha h),
    fun a ha hne => ?_, fun a ha hne j hj => ?_⟩
  · by_cases h12 : (readDesc (rawMemOf m₂) ee a).toNat.testBit 7 =
        (readDesc (rawMemOf m₁) ee a).toNat.testBit 7
    · have h23 : (readDesc (rawMemOf m₃) ee a).toNat.testBit 7 ≠
          (readDesc (rawMemOf m₂) ee a).toNat.testBit 7 := by rw [h12]; exact hne
      have h51 := h₂.dbDbm a ha h23
      rwa [h₁.bits a ha 51 (by decide) (by decide) (by decide)] at h51
    · exact h₁.dbDbm a ha h12
  · rcases hne with h10 | h7
    · by_cases h12 : (readDesc (rawMemOf m₂) ee a).toNat.testBit 10 =
          (readDesc (rawMemOf m₁) ee a).toNat.testBit 10
      · exact h₂.afDom a ha (Or.inl (by rw [h12]; exact h10)) j hj
      · exact h₂.dom _ (h₁.afDom a ha (Or.inl h12) j hj)
    · by_cases h12 : (readDesc (rawMemOf m₂) ee a).toNat.testBit 7 =
          (readDesc (rawMemOf m₁) ee a).toNat.testBit 7
      · exact h₂.afDom a ha (Or.inr (by rw [h12]; exact h7)) j hj
      · exact h₂.dom _ (h₁.afDom a ha (Or.inr h12) j hj)

theorem afOnlyFlagStep_trans {ee : Bool} {m₁ m₂ m₃ : Std.ExtHashMap Nat (BitVec 8)}
    (h₁ : AFOnlyFlagStep ee m₁ m₂) (h₂ : AFOnlyFlagStep ee m₂ m₃) :
    AFOnlyFlagStep ee m₁ m₃ :=
  ⟨flagStep_trans h₁.1 h₂.1, fun a ha => (h₂.2 a ha).trans (h₁.2 a ha)⟩

/-! ## `FlagStep` from `applyUpdate` of any `translate` alt -/

private theorem leafUpdate_flag_spec {a : Nat} {d : BitVec 64} {af db : Bool} {u : LeafUpdate}
    (hu : leafUpdate a d af db = some u) :
    u.addr = a ∧ u.old = d ∧
    (∀ k < 64, k ≠ 7 → k ≠ 10 → u.new.toNat.testBit k = d.toNat.testBit k) ∧
    (d.toNat.testBit 10 = true → u.new.toNat.testBit 10 = true) ∧
    (d.toNat.testBit 7 = false → u.new.toNat.testBit 7 = false) ∧
    (db = false → u.new.toNat.testBit 7 = d.toNat.testBit 7) := by
  unfold leafUpdate at hu
  dsimp only at hu
  let n1 : BitVec 64 := if af then d ||| (1#64 <<< 10) else d
  let n2 : BitVec 64 := if db then n1 &&& ~~~(1#64 <<< 7) else n1
  have hu' : (if (n2 != d) = true then some { addr := a, old := d, new := n2 } else none) =
      some u := hu
  by_cases hne : (n2 != d) = true
  · simp only [hne, ↓reduceIte, Option.some.injEq] at hu'
    subst hu'
    have h10b : ∀ k < 64, k ≠ 10 → Nat.testBit 1024 k = false := by
      intro k hk h10
      have hall : ∀ m : Fin 64, m.val ≠ 10 → Nat.testBit 1024 m.val = false := by decide
      exact hall ⟨k, hk⟩ h10
    have h7b : ∀ k < 64, k ≠ 7 → Nat.testBit 18446744073709551487 k = true := by
      intro k hk h7
      have hall : ∀ m : Fin 64, m.val ≠ 7 →
          Nat.testBit 18446744073709551487 m.val = true := by decide
      exact hall ⟨k, hk⟩ h7
    refine ⟨rfl, rfl, fun k hk h7 h10 => ?_, fun h10 => ?_, fun h7 => ?_, fun hdb => ?_⟩
    · dsimp only [n2, n1]
      cases af <;> cases db <;>
        simp [BitVec.toNat_or, BitVec.toNat_and, Nat.testBit_or, Nat.testBit_and,
          h10b k hk h10, h7b k hk h7]
    · dsimp only [n2, n1]
      cases af <;> cases db <;>
        simp [BitVec.toNat_or, BitVec.toNat_and, Nat.testBit_or, Nat.testBit_and, h10,
          h7b 10 (by decide) (by decide)]
    · dsimp only [n2, n1]
      cases af <;> cases db <;>
        simp [BitVec.toNat_or, BitVec.toNat_and, Nat.testBit_or, Nat.testBit_and, h7,
          h10b 7 (by decide) (by decide)]
    · subst hdb; dsimp only [n2, n1]
      cases af <;>
        simp [BitVec.toNat_or, Nat.testBit_or, h10b 7 (by decide) (by decide)]
  · simp only [hne] at hu'; cases hu'

private theorem walkFrom_ok_spec' (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ fuel level base t lvl a d tp, base % 8 = 0 →
      (c.walkFrom m va fuel level base t).2 = .ok (lvl, a, d, tp) →
      a % 8 = 0 ∧ d = readDesc m c.ee a
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, level, base, t, lvl, a, d, tp, hb, h => by
    unfold Cfg.walkFrom at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · exact walkFrom_ok_spec' c m va fuel (level + 1) (c.nextTable _) _ lvl a d tp
            (nextTable_mod8 c _) h
        · split at h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · cases h; exact ⟨descAddr_mod8 c level base va hb, rfl⟩
          · cases h

private theorem translate_alt_flag_spec (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    {alt : Alt} (halt : alt ∈ (translate c m acc va).alts) {u : LeafUpdate}
    (hu : alt.update = some u) :
    u.addr % 8 = 0 ∧ u.old = readDesc m c.ee u.addr ∧
    ∃ af db, leafUpdate u.addr u.old af db = some u ∧
      (db = true → c.dbmWritable u.old.toNat = true ∧ acc.write = true) := by
  unfold translate at halt
  split at halt
  · simp only [List.mem_singleton] at halt; subst halt; cases hu
  · dsimp only at halt
    generalize hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = res at halt
    rcases res with ⟨reads, w⟩
    cases w with
    | error e => simp only [List.mem_singleton] at halt; subst halt; cases hu
    | ok leaf =>
      rcases leaf with ⟨level, a, d, tp⟩
      have hspec := walkFrom_ok_spec' c m va 4 c.startLevel c.tableBase0 {} level a d tp
        (tableBase0_mod8 c) (by rw [hw])
      have hfl : ∀ k, alt ∈
          ((if c.ha && !d.toNat.testBit 10 then [false, true] else [false]).flatMap
          fun af => (if k == FaultKind.alignment && (c.dbmWritable d.toNat && acc.write) then
            [false, true] else [false]).map fun db =>
            { outcome := Outcome.fault k level, update := leafUpdate a d af db : Alt }) →
          ∃ af db, leafUpdate a d af db = some u ∧
            (db = true → c.dbmWritable d.toNat = true ∧ acc.write = true) := by
        intro k hm
        simp only [List.mem_flatMap, List.mem_map] at hm
        obtain ⟨af, _, db, hdbm, heq⟩ := hm
        subst heq
        refine ⟨af, db, hu, fun hdb => ?_⟩
        subst hdb
        split at hdbm
        · rename_i hc; simp only [Bool.and_eq_true] at hc; exact hc.2
        · simp at hdbm
      have hleaf : ∃ af db, leafUpdate a d af db = some u ∧
          (db = true → c.dbmWritable d.toNat = true ∧ acc.write = true) := by
        dsimp only at halt
        by_cases h1 : (!acc.fetch && (c.attrs acc d.toNat).device && !acc.aligned) = true
        · rw [ite_eq_left h1] at halt; exact hfl .alignment halt
        · rw [ite_eq_right h1] at halt
          by_cases h2 :
              (acc.fetch && (c.attrs acc d.toNat).device && (c.el0Perms tp d.toNat).x) = true
          · rw [ite_eq_left h2] at halt
            rcases List.mem_append.mp halt with hm | hm
            · exact hfl .permission hm
            · cases List.mem_singleton.mp hm
              refine ⟨_, _, hu, fun hdb => ?_⟩
              simp only [Bool.and_eq_true] at hdb; exact hdb
          · rw [ite_eq_right h2] at halt
            by_cases h3 : ((if acc.fetch = true then !(c.el0Perms tp d.toNat).x
                else acc.read && !(c.el0Perms tp d.toNat).r ||
                  acc.write && !(c.el0Perms tp d.toNat).w) = true)
            · rw [ite_eq_left h3] at halt; exact hfl .permission halt
            · rw [ite_eq_right h3] at halt
              cases List.mem_singleton.mp halt
              refine ⟨_, _, hu, fun hdb => ?_⟩
              simp only [Bool.and_eq_true] at hdb; exact hdb
      obtain ⟨af, db, hlu, hdb⟩ := hleaf
      obtain ⟨ha, hd, _, _, _, _⟩ := leafUpdate_flag_spec hlu
      subst ha; subst hd
      exact ⟨hspec.1, hspec.2, af, db, hlu, hdb⟩

private theorem byte_slot_testBit (x s k : Nat) :
    (((x >>> s) % 2 ^ 8) <<< s).testBit k = (decide (s ≤ k ∧ k < s + 8) && x.testBit k) := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : s ≤ k
  · by_cases h2 : k - s < 8
    · have : s + (k - s) = k := by omega
      simp [h1, h2, show k < s + 8 by omega, this]
    · simp [h1, h2, show ¬(k < s + 8) by omega]
  · simp [h1]

private theorem byte_slot0_testBit (x k : Nat) :
    (x % 2 ^ 8).testBit k = (decide (k < 8) && x.testBit k) := by
  simpa only [Nat.shiftRight_zero, Nat.shiftLeft_zero, Nat.zero_le, true_and, Nat.zero_add] using
    byte_slot_testBit x 0 k

private theorem nat_byte_reassemble_le (x k : Nat) (hk : k < 64) :
    (((x % 2 ^ 8) ||| (((x >>> 8) % 2 ^ 8) <<< 8) ||| (((x >>> 16) % 2 ^ 8) <<< 16) |||
      (((x >>> 24) % 2 ^ 8) <<< 24) ||| (((x >>> 32) % 2 ^ 8) <<< 32) |||
      (((x >>> 40) % 2 ^ 8) <<< 40) ||| (((x >>> 48) % 2 ^ 8) <<< 48) |||
      (((x >>> 56) % 2 ^ 8) <<< 56)).testBit k) = x.testBit k := by
  simp only [Nat.testBit_or, byte_slot0_testBit, byte_slot_testBit]
  cases hb : x.testBit k
  · simp
  · simp only [Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega

private theorem nat_byte_reassemble_be (x k : Nat) (hk : k < 64) :
    (((((x >>> 56) % 2 ^ 8) <<< 56) ||| (((x >>> 48) % 2 ^ 8) <<< 48) |||
      (((x >>> 40) % 2 ^ 8) <<< 40) ||| (((x >>> 32) % 2 ^ 8) <<< 32) |||
      (((x >>> 24) % 2 ^ 8) <<< 24) ||| (((x >>> 16) % 2 ^ 8) <<< 16) |||
      (((x >>> 8) % 2 ^ 8) <<< 8) ||| (x % 2 ^ 8)).testBit k) = x.testBit k := by
  simp only [Nat.testBit_or, byte_slot0_testBit, byte_slot_testBit]
  cases hb : x.testBit k
  · simp
  · simp only [Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem testBit_readDesc_applyUpdate_hit (ee : Bool) (s : State) (u : LeafUpdate) :
    readDesc (memOf { s with mem := applyUpdate ee s.mem (some u) }) ee u.addr = u.new := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h0 : memOf { s with mem := applyUpdate ee s.mem (some u) } u.addr =
      BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 else 0))) := by
    simpa only [Nat.add_zero, Nat.sub_zero] using applyUpdate_memOf_hit (ee := ee) (s := s)
      (u := u) (j := 0) (by omega)
  simp only [readDesc, List.range, List.range.loop, List.foldl_cons, List.foldl_nil,
    Nat.add_zero, h0, applyUpdate_memOf_hit (by omega : 1 < 8),
    applyUpdate_memOf_hit (by omega : 2 < 8), applyUpdate_memOf_hit (by omega : 3 < 8),
    applyUpdate_memOf_hit (by omega : 4 < 8), applyUpdate_memOf_hit (by omega : 5 < 8),
    applyUpdate_memOf_hit (by omega : 6 < 8), applyUpdate_memOf_hit (by omega : 7 < 8),
    BitVec.getLsbD, BitVec.toNat_ofNat, Nat.zero_or, Nat.testBit_mod_two_pow, hk,
    decide_true, Bool.true_and]
  cases ee
  · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.shiftRight_zero,
      Nat.shiftLeft_zero] using nat_byte_reassemble_le u.new.toNat k hk
  · simpa only [↓reduceIte, Nat.reduceSub, Nat.reduceMul, Nat.shiftRight_zero,
      Nat.shiftLeft_zero] using nat_byte_reassemble_be u.new.toNat k hk


/-- Any hardware AF/DBM update `alt.update` produced by `translate` yields a `FlagStep`. -/
theorem flagStep_applyUpdate {c₀ : Cfg} {s : State} {acc₀ : Access} {va₀ : BitVec 64}
    {alt : Alt} (halt : alt ∈ (translate c₀ (memOf s) acc₀ va₀).alts) :
    FlagStep c₀.ee s.mem (applyUpdate c₀.ee s.mem alt.update) := by
  cases hu : alt.update with
  | none => simpa [applyUpdate] using flagStep_refl c₀.ee s.mem
  | some u =>
    obtain ⟨hu8, huold, af, db, hlu, hdb⟩ :=
      translate_alt_flag_spec c₀ (memOf s) acc₀ va₀ halt hu
    obtain ⟨_, _, hbits, haf, hdbm, hdbFalse⟩ := leafUpdate_flag_spec hlu
    have hread_hit : ∀ k < 64,
        (readDesc (rawMemOf (applyUpdate c₀.ee s.mem (some u))) c₀.ee u.addr).toNat.testBit k =
          u.new.toNat.testBit k := fun k _ => by
      have h := testBit_readDesc_applyUpdate_hit c₀.ee s u
      exact congrArg (fun v : BitVec 64 => v.toNat.testBit k) h
    have hread_ne : ∀ a, a % 8 = 0 → a ≠ u.addr →
        readDesc (rawMemOf (applyUpdate c₀.ee s.mem (some u))) c₀.ee a =
          readDesc (rawMemOf s.mem) c₀.ee a := by
      intro a ha hne
      exact readDesc_applyUpdate_ne (ee := c₀.ee) (ee' := c₀.ee) (s := s) (u := u) ha hu8 hne
    refine ⟨fun a ha => isSome_applyUpdate_mono c₀.ee s.mem (some u) ha,
      fun a ha k hk h7 h10 => ?_, fun a ha h10 => ?_, fun a ha h7 => ?_, fun a ha hne => ?_,
      fun a ha hne j hj => ?_⟩
    · by_cases heq : a = u.addr
      · subst heq; rw [hread_hit k hk, hbits k hk h7 h10, huold]; rfl
      · rw [hread_ne a ha heq]
    · by_cases heq : a = u.addr
      · subst heq; rw [hread_hit 10 (by decide)]; exact haf (huold ▸ h10)
      · rw [hread_ne a ha heq]; exact h10
    · by_cases heq : a = u.addr
      · subst heq; rw [hread_hit 7 (by decide)]; exact hdbm (huold ▸ h7)
      · rw [hread_ne a ha heq]; exact h7
    · by_cases heq : a = u.addr
      · subst heq
        rw [hread_hit 7 (by decide)] at hne
        cases hdbv : db
        · exact absurd (by rw [hdbFalse hdbv, huold]; rfl) hne
        · have hw := (hdb hdbv).1
          unfold Cfg.dbmWritable at hw
          simp only [Bool.and_eq_true] at hw
          change (readDesc (memOf s) c₀.ee u.addr).toNat.testBit 51 = true; rw [← huold]; exact hw.2
      · rw [hread_ne a ha heq] at hne; exact absurd rfl hne
    · by_cases heq : a = u.addr
      · subst heq
        exact (isSome_applyUpdate_iff c₀.ee s.mem u (u.addr + j)).mpr (Or.inr ⟨by omega, by omega⟩)
      · rw [hread_ne a ha heq] at hne
        exact hne.elim (fun h1 => absurd rfl h1) (fun h2 => absurd rfl h2)

/-- Any read/fetch (`acc₀.write = false`) `translate` alt produces an `AFOnlyFlagStep`. -/
theorem afOnlyFlagStep_applyUpdate {c₀ : Cfg} {s : State} {acc₀ : Access} {va₀ : BitVec 64}
    {alt : Alt} (halt : alt ∈ (translate c₀ (memOf s) acc₀ va₀).alts)
    (hro : acc₀.write = false) :
    AFOnlyFlagStep c₀.ee s.mem (applyUpdate c₀.ee s.mem alt.update) := by
  refine ⟨flagStep_applyUpdate halt, ?_⟩
  cases hu : alt.update with
  | none => intro a _; simp [applyUpdate]
  | some u =>
    obtain ⟨hu8, huold, af, db, hlu, hdb⟩ :=
      translate_alt_flag_spec c₀ (memOf s) acc₀ va₀ halt hu
    obtain ⟨_, _, _, _, _, hdbFalse⟩ := leafUpdate_flag_spec hlu
    have hdb0 : db = false := by
      cases hdbv : db
      · rfl
      · have hw := (hdb hdbv).2; rw [hro] at hw; cases hw
    intro a ha
    change Nat.testBit
        (readDesc (memOf { s with mem := applyUpdate c₀.ee s.mem (some u) }) c₀.ee a).toNat 7 =
      (readDesc (memOf s) c₀.ee a).toNat.testBit 7
    by_cases heq : a = u.addr
    · subst heq
      rw [testBit_readDesc_applyUpdate_hit c₀.ee s u, hdbFalse hdb0, huold]
    · rw [readDesc_applyUpdate_ne (ee := c₀.ee) (ee' := c₀.ee) (s := s) (u := u) ha hu8 heq]

/-- `okResult` corollary of `flagStep_applyUpdate`. -/
theorem flagStep_applyUpdate_okResult {c₀ : Cfg} {s : State} {acc₀ : Access} {va₀ : BitVec 64}
    {pa₀ : Nat} {upd : Option LeafUpdate}
    (hok : okResult (translate c₀ (memOf s) acc₀ va₀) = some (pa₀, upd)) :
    FlagStep c₀.ee s.mem (applyUpdate c₀.ee s.mem upd) := by
  obtain ⟨attrs, nG, gp, hsing⟩ := IsaWitness.Std.UserView.okResult_singleton _ pa₀ upd hok
  exact flagStep_applyUpdate (alt := { outcome := .ok pa₀ attrs nG gp, update := upd })
    (by rw [hsing]; exact List.mem_cons_self ..)

/-- `okResult` corollary of `afOnlyFlagStep_applyUpdate` (for fetches and reads). -/
theorem afOnlyFlagStep_applyUpdate_okResult {c₀ : Cfg} {s : State} {acc₀ : Access}
    {va₀ : BitVec 64} {pa₀ : Nat} {upd : Option LeafUpdate}
    (hok : okResult (translate c₀ (memOf s) acc₀ va₀) = some (pa₀, upd))
    (hro : acc₀.write = false) :
    AFOnlyFlagStep c₀.ee s.mem (applyUpdate c₀.ee s.mem upd) := by
  obtain ⟨attrs, nG, gp, hsing⟩ := IsaWitness.Std.UserView.okResult_singleton _ pa₀ upd hok
  exact afOnlyFlagStep_applyUpdate (alt := { outcome := .ok pa₀ attrs nG gp, update := upd })
    (by rw [hsing]; exact List.mem_cons_self ..) hro

/-! ## Descriptor field & walk preservation under `FlagStep` -/

private theorem field_eq_of_flagBits {x y hi lo : Nat} (hle : lo ≤ hi) (hhi : hi < 64)
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k)
    (hk : ∀ k, lo ≤ k → k ≤ hi → k ≠ 7 ∧ k ≠ 10) :
    field x hi lo = field y hi lo := by
  unfold field
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hi' : i < hi + 1 - lo
  · simp only [hi', decide_true, Bool.true_and]
    exact h (lo + i) (by omega) (hk (lo + i) (by omega) (by omega)).1
      (hk (lo + i) (by omega) (by omega)).2
  · simp only [hi', decide_false, Bool.false_and]

private theorem nextTable_eq_of_flagBits (c : Cfg) {x y : Nat}
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k) :
    c.nextTable x = c.nextTable y := by
  unfold Cfg.nextTable; dsimp only
  have hg : 12 ≤ granuleBits c.tgx := by cases c.tgx <;> decide
  have hg47 : granuleBits c.tgx ≤ 47 := by cases c.tgx <;> decide
  rw [field_eq_of_flagBits hg47 (by omega) h (fun k _ _ => by omega),
      field_eq_of_flagBits (by omega) (by omega) h (fun k _ _ => by omega)]

private theorem leafBase_eq_of_flagBits (c : Cfg) (level : Nat) {x y : Nat}
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k) :
    c.leafBase level x = c.leafBase level y := by
  unfold Cfg.leafBase; dsimp only
  have hg : 12 ≤ granuleBits c.tgx := by cases c.tgx <;> decide
  have hlo : 12 ≤ granuleBits c.tgx + stride c.tgx * (3 - level) := by omega
  by_cases h47 : granuleBits c.tgx + stride c.tgx * (3 - level) ≤ 47
  · rw [field_eq_of_flagBits h47 (by omega) h (fun k _ _ => by omega),
        field_eq_of_flagBits (by omega) (by omega) h (fun k _ _ => by omega)]
  · have hfld : ∀ z, field z 47 (granuleBits c.tgx + stride c.tgx * (3 - level)) = 0 := by
      intro z; unfold field
      have hz : 47 + 1 - (granuleBits c.tgx + stride c.tgx * (3 - level)) = 0 := by omega
      rw [hz]; exact Nat.mod_one _
    rw [hfld x, hfld y, field_eq_of_flagBits (by omega) (by omega) h (fun k _ _ => by omega)]

private theorem outputAddr_eq_of_flagBits (c : Cfg) (level : Nat) (va : BitVec 64) {x y : Nat}
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k) :
    c.outputAddr level (c.leafBase level x) x va =
      c.outputAddr level (c.leafBase level y) y va := by
  unfold Cfg.outputAddr Cfg.contiguous
  rw [leafBase_eq_of_flagBits c level h, h 52 (by decide) (by decide) (by decide)]

private theorem add_eq_of_flagBits (t : TablePerms) {x y : Nat}
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k) :
    t.add x = t.add y := by
  unfold TablePerms.add
  rw [field_eq_of_flagBits (by omega) (by omega) h (fun k _ _ => by omega),
      h 60 (by decide) (by decide) (by decide),
      h 59 (by decide) (by decide) (by decide)]

private theorem attrs_eq_of_flagBits (c : Cfg) (acc : Access) {x y : Nat}
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k) :
    c.attrs acc x = c.attrs acc y := by
  unfold Cfg.attrs; dsimp only
  rw [field_eq_of_flagBits (by omega) (by omega) h (fun k _ _ => by omega),
      field_eq_of_flagBits (by omega) (by omega) h (fun k _ _ => by omega)]

private theorem el0Perms_eq_of_flagStep (c : Cfg) (t : TablePerms) {d₁ d₂ : Nat}
    (hbits : ∀ k < 64, k ≠ 7 → k ≠ 10 → d₂.testBit k = d₁.testBit k)
    (hdbDbm : d₂.testBit 7 ≠ d₁.testBit 7 → d₁.testBit 51 = true)
    (hguard : (c.ha = true ∧ c.hd = true) ∨ d₂.testBit 7 = d₁.testBit 7) :
    c.el0Perms t d₂ = c.el0Perms t d₁ := by
  unfold Cfg.el0Perms; dsimp only
  have h54 := hbits 54 (by decide) (by decide) (by decide)
  have h51 := hbits 51 (by decide) (by decide) (by decide)
  have h6 := hbits 6 (by decide) (by decide) (by decide)
  have hdbmEq : c.dbmWritable d₂ = c.dbmWritable d₁ := by
    unfold Cfg.dbmWritable; rw [h51]
  have hapEq : (if c.dbmWritable d₂ then field d₂ 7 6 &&& 1 else field d₂ 7 6) =
      (if c.dbmWritable d₁ then field d₁ 7 6 &&& 1 else field d₁ 7 6) := by
    rw [hdbmEq]
    by_cases h7 : d₂.testBit 7 = d₁.testBit 7
    · have hf76 : field d₂ 7 6 = field d₁ 7 6 := by
        unfold field; apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
          Nat.testBit_shiftRight, Nat.testBit_shiftRight]
        by_cases hi : i < 2
        · simp only [hi, decide_true, Bool.true_and]
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl
          · simpa using h6
          · simpa using h7
        · simp only [hi, decide_false, Bool.false_and]
      rw [hf76]
    · rcases hguard with ⟨hha, hhd⟩ | h7'
      · have h51t := hdbDbm h7
        have hdw : c.dbmWritable d₁ = true := by
          unfold Cfg.dbmWritable; simp [hha, hhd, h51t]
        rw [hdw]; simp only [↓reduceIte]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and]
        cases i with
        | zero =>
          simp only [field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          simpa using h6
        | succ n =>
          have : Nat.testBit 1 (n + 1) = false := by
            rw [Nat.testBit_succ]; simp
          simp [this]
      · exact absurd h7' h7
  rw [hapEq, h54]

private theorem walkFrom_ok_of_flagStep (c : Cfg) {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)}
    (hf : FlagStep c.ee m₁ m₂) (va : BitVec 64) :
    ∀ fuel level base t, base % 8 = 0 →
      ∀ lvl a d₁ tp,
        (c.walkFrom (rawMemOf m₁) va fuel level base t).2 = .ok (lvl, a, d₁, tp) →
        a % 8 = 0 ∧ d₁ = readDesc (rawMemOf m₁) c.ee a ∧
        (c.walkFrom (rawMemOf m₂) va fuel level base t).2 =
          .ok (lvl, a, readDesc (rawMemOf m₂) c.ee a, tp)
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, level, base, t, hb, lvl, a, d₁, tp, h => by
    unfold Cfg.walkFrom at h ⊢; dsimp only at h ⊢
    split at h
    · cases h
    · rename_i hoor
      rw [ite_eq_right hoor]
      have ha8 : c.descAddr level base va % 8 = 0 := descAddr_mod8 c level base va hb
      have hbits := hf.bits _ ha8
      have hb0 := hbits 0 (by decide) (by decide) (by decide)
      have hb1 := hbits 1 (by decide) (by decide) (by decide)
      have hnt := nextTable_eq_of_flagBits c hbits
      have hadd := add_eq_of_flagBits t hbits
      let d1 := readDesc (rawMemOf m₁) c.ee (c.descAddr level base va)
      let d2 := readDesc (rawMemOf m₂) c.ee (c.descAddr level base va)
      by_cases h0 : (!d1.toNat.testBit 0) = true
      · rw [ite_eq_left h0] at h; cases h
      · rw [ite_eq_right h0] at h
        rw [ite_eq_right (by change (!d2.toNat.testBit 0) ≠ true; rwa [hb0])]
        by_cases h1 : (d1.toNat.testBit 1 && level != 3) = true
        · rw [ite_eq_left h1] at h
          rw [ite_eq_left (by change (d2.toNat.testBit 1 && level != 3) = true; rwa [hb1]),
            hnt, hadd]
          have ih := walkFrom_ok_of_flagStep c hf va fuel (level + 1) (c.nextTable d1.toNat)
            (if c.hpd = true then t else t.add d1.toNat) (nextTable_mod8 c _) lvl a d₁ tp h
          exact ⟨ih.1, ih.2.1, ih.2.2⟩
        · rw [ite_eq_right h1] at h
          rw [ite_eq_right (by change (d2.toNat.testBit 1 && level != 3) ≠ true; rwa [hb1])]
          have hblk : (d2.toNat.testBit 1 || c.blockOK level) =
              (d1.toNat.testBit 1 || c.blockOK level) := by rw [hb1]
          have hctg : c.contiguous level d2.toNat = c.contiguous level d1.toNat := by
            unfold Cfg.contiguous; rw [hbits 52 (by decide) (by decide) (by decide)]
          have h16 : d2.toNat.testBit 16 = d1.toNat.testBit 16 :=
            hbits 16 (by decide) (by decide) (by decide)
          have hoa : c.outputAddr level (c.leafBase level d2.toNat) d2.toNat va =
              c.outputAddr level (c.leafBase level d1.toNat) d1.toNat va :=
            outputAddr_eq_of_flagBits c level va hbits
          rw [hblk, hctg, h16, hoa]
          split at h
          · rename_i hblkT
            rw [ite_eq_left hblkT]
            split at h
            · cases h
            · rename_i hctgF
              rw [ite_eq_right hctgF]
              split at h
              · cases h
              · rename_i h16F
                rw [ite_eq_right h16F]
                split at h
                · cases h
                · rename_i hoaF
                  rw [ite_eq_right hoaF]
                  by_cases haf : (!d1.toNat.testBit 10 && !c.ha) = true
                  · rw [ite_eq_left haf] at h; cases h
                  · rw [ite_eq_right haf] at h
                    have haf2 : (!d2.toNat.testBit 10 && !c.ha) = false := by
                      cases hha : c.ha
                      · simp only [hha, Bool.not_false, Bool.and_true, Bool.not_eq_true'] at haf ⊢
                        have h10t : d1.toNat.testBit 10 = true := by
                          cases hb10 : d1.toNat.testBit 10 <;> simp_all
                        have hm := hf.afMono _ ha8 h10t
                        change (!d2.toNat.testBit 10) = false
                        rw [hm]; rfl
                      · simp
                    rw [ite_eq_right (by rw [haf2]; decide)]
                    cases h
                    exact ⟨ha8, rfl, rfl⟩
          · cases h

private theorem walkLeaf_fst_nil' (c : Cfg) (level base : Nat) (va : BitVec 64) (t : TablePerms)
    (d : BitVec 64) :
    ((if (d.toNat.testBit 1 || c.blockOK level) = true then
      if (c.contiguous level d.toNat &&
          decide (granuleBits c.tgx + stride c.tgx * (3 - level) +
            contiguousLog c.tgx level > c.iaBits) && c.contigFault) = true then
        (([] : List Nat), Except.error (FaultKind.translation, level))
      else if (decide (level < 3) && d.toNat.testBit 16 && c.nTFault) = true then
        ([], Except.error (FaultKind.translation, level))
      else if c.oaOutOfRange (c.outputAddr level (c.leafBase level d.toNat) d.toNat va) = true then
        ([], Except.error (FaultKind.addressSize, level))
      else if (!d.toNat.testBit 10 && !c.ha) = true then
        ([], Except.error (FaultKind.accessFlag, level))
      else ([], Except.ok (level, c.descAddr level base va, d, t))
    else ([], Except.error (FaultKind.translation, level))) :
      List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)).1 = [] := by
  split
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split <;> rfl
  · rfl

private theorem walkFrom_reads_eq_of_flagStep (c : Cfg) {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)}
    (hf : FlagStep c.ee m₁ m₂) (va : BitVec 64) :
    ∀ fuel level base t₁ t₂, base % 8 = 0 →
      (c.walkFrom (rawMemOf m₂) va fuel level base t₁).1 =
        (c.walkFrom (rawMemOf m₁) va fuel level base t₂).1
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, level, base, t₁, t₂, hb => by
    unfold Cfg.walkFrom; dsimp only
    split
    · rfl
    · have ha8 : c.descAddr level base va % 8 = 0 := descAddr_mod8 c level base va hb
      have hbits := hf.bits _ ha8
      have hb0 := hbits 0 (by decide) (by decide) (by decide)
      have hb1 := hbits 1 (by decide) (by decide) (by decide)
      have hnt := nextTable_eq_of_flagBits c hbits
      let d1 := readDesc (rawMemOf m₁) c.ee (c.descAddr level base va)
      let d2 := readDesc (rawMemOf m₂) c.ee (c.descAddr level base va)
      apply congrArg (List.cons (c.descAddr level base va))
      by_cases h0 : (!d1.toNat.testBit 0) = true
      · rw [ite_eq_left (by rw [hb0]; exact h0), ite_eq_left h0]
      · rw [ite_eq_right (by rw [hb0]; exact h0), ite_eq_right h0]
        by_cases h1 : (d1.toNat.testBit 1 && level != 3) = true
        · rw [ite_eq_left (by rw [hb1]; exact h1), ite_eq_left h1, hnt]
          exact walkFrom_reads_eq_of_flagStep c hf va fuel (level + 1) (c.nextTable d1.toNat)
            _ _ (nextTable_mod8 c _)
        · rw [ite_eq_right (by rw [hb1]; exact h1), ite_eq_right h1]
          exact (walkLeaf_fst_nil' c level base va t₁ d2).trans
            (walkLeaf_fst_nil' c level base va t₂ d1).symm

/-- `FlagStep` preserves the descriptor read set of every walk. -/
theorem translate_reads_eq_of_flagStep (c : Cfg) {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)}
    (hf : FlagStep c.ee m₁ m₂) (acc : Access) (va : BitVec 64) :
    (translate c (rawMemOf m₂) acc va).reads = (translate c (rawMemOf m₁) acc va).reads := by
  unfold translate
  split
  · rfl
  · dsimp only
    have hstep := walkFrom_reads_eq_of_flagStep c hf va 4 c.startLevel c.tableBase0 {} {}
      (tableBase0_mod8 c)
    cases h1 : c.walkFrom (rawMemOf m₂) va 4 c.startLevel c.tableBase0 {} with
    | mk r1 w1 =>
      cases h2 : c.walkFrom (rawMemOf m₁) va 4 c.startLevel c.tableBase0 {} with
      | mk r2 w2 =>
        rw [h1, h2] at hstep
        cases w1 <;> cases w2 <;> exact hstep

/-- Generic translation-keep under `FlagStep`: if `okResult (translate c (rawMemOf m₁) acc va)
= some (pa, upd₁)` and either `(c.ha ∧ c.hd)` or bit 7 is unchanged, then `translate` in `m₂`
produces `okResult = some (pa, upd₂)` with the **exact same `pa`** and the **exact same
`fetchInstrGp`**. -/
theorem translate_okResult_keep_of_flagStep (c : Cfg) {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)}
    (hf : FlagStep c.ee m₁ m₂)
    (hguard : (c.ha = true ∧ c.hd = true) ∨
      ∀ a, a % 8 = 0 →
        (readDesc (rawMemOf m₂) c.ee a).toNat.testBit 7 =
          (readDesc (rawMemOf m₁) c.ee a).toNat.testBit 7)
    (acc : Access) (va : BitVec 64) {pa : Nat} {upd₁ : Option LeafUpdate}
    (hok : okResult (translate c (rawMemOf m₁) acc va) = some (pa, upd₁)) :
    (∃ upd₂, okResult (translate c (rawMemOf m₂) acc va) = some (pa, upd₂) ∧
      ∀ p, ((applyUpdate c.ee m₁ upd₁).get? p).isSome →
        ((applyUpdate c.ee m₂ upd₂).get? p).isSome) ∧
    fetchInstrGp (translate c (rawMemOf m₂) acc va) =
      fetchInstrGp (translate c (rawMemOf m₁) acc va) := by
  unfold translate at hok ⊢
  split at hok
  · simp [okResult] at hok
  · rename_i hbad
    rw [ite_eq_right hbad]
    dsimp only at hok ⊢
    cases hw1 : c.walkFrom (rawMemOf m₁) va 4 c.startLevel c.tableBase0 {} with
    | mk r1 w1 =>
      rw [hw1] at hok
      cases w1 with
      | error e => simp [okResult] at hok
      | ok leaf =>
        rcases leaf with ⟨lvl, a, d₁, tp⟩
        have ⟨ha8, hd1, hw2⟩ := walkFrom_ok_of_flagStep c hf va 4 c.startLevel c.tableBase0 {}
          (tableBase0_mod8 c) lvl a d₁ tp (by rw [hw1])
        let d₂ := readDesc (rawMemOf m₂) c.ee a
        have hbits : ∀ k < 64, k ≠ 7 → k ≠ 10 → d₂.toNat.testBit k = d₁.toNat.testBit k := by
          rw [hd1]; exact hf.bits a ha8
        have hdbDbm : d₂.toNat.testBit 7 ≠ d₁.toNat.testBit 7 → d₁.toNat.testBit 51 = true := by
          rw [hd1]; exact hf.dbDbm a ha8
        have hgr : (c.ha = true ∧ c.hd = true) ∨ d₂.toNat.testBit 7 = d₁.toNat.testBit 7 :=
          hguard.elim Or.inl fun h => Or.inr (by rw [hd1]; exact h a ha8)
        have hattrs := attrs_eq_of_flagBits c acc hbits
        have hperms := el0Perms_eq_of_flagStep c tp hbits hdbDbm hgr
        have hoa := outputAddr_eq_of_flagBits c lvl va hbits
        have h50 : d₂[50] = d₁[50] := by
          have := hbits 50 (by decide) (by decide) (by decide)
          simpa [BitVec.getElem_eq_testBit_toNat] using this
        cases hwm2 : c.walkFrom (rawMemOf m₂) va 4 c.startLevel c.tableBase0 {} with
        | mk r2 w2 =>
          rw [hwm2] at hw2; dsimp only at hw2; subst hw2
          dsimp only at hok ⊢
          refine ⟨?_, by rw [ite_eq_right hbad]; simp only [fetchInstrGp]; exact congrArg some h50⟩
          · rw [hattrs, hperms, hoa]
            by_cases h1 : (!acc.fetch && (c.attrs acc d₁.toNat).device && !acc.aligned) = true
            · rw [ite_eq_left h1] at hok
              cases hha1 : (c.ha && !d₁.toNat.testBit 10) <;>
                cases hdb1 : (c.dbmWritable d₁.toNat && acc.write) <;>
                simp [okResult, hha1, hdb1] at hok
            · rw [ite_eq_right h1] at hok ⊢
              by_cases h2 :
                  (acc.fetch && (c.attrs acc d₁.toNat).device && (c.el0Perms tp d₁.toNat).x) = true
              · rw [ite_eq_left h2] at hok
                cases hha1 : (c.ha && !d₁.toNat.testBit 10) <;>
                  simp [okResult, hha1] at hok
              · rw [ite_eq_right h2] at hok ⊢
                by_cases h3 : ((if acc.fetch = true then !(c.el0Perms tp d₁.toNat).x
                    else acc.read && !(c.el0Perms tp d₁.toNat).r ||
                      acc.write && !(c.el0Perms tp d₁.toNat).w) = true)
                · rw [ite_eq_left h3] at hok
                  cases hha1 : (c.ha && !d₁.toNat.testBit 10) <;>
                    simp [okResult, hha1] at hok
                · rw [ite_eq_right h3] at hok ⊢
                  simp only [okResult, Option.some.injEq, Prod.mk.injEq] at hok
                  refine ⟨leafUpdate a d₂ c.ha (c.dbmWritable d₂.toNat && acc.write),
                    by simp only [okResult, hok.1]; rfl, fun p hp => ?_⟩
                  rw [← hok.2] at hp
                  cases hu1 : leafUpdate a d₁ c.ha
                      (c.dbmWritable d₁.toNat && acc.write) with
                  | none =>
                    rw [hu1, applyUpdate] at hp
                    exact isSome_applyUpdate_mono c.ee m₂ _ (hf.dom p hp)
                  | some u1 =>
                    rw [hu1] at hp
                    have haddr1 := (leafUpdate_flag_spec hu1).1
                    rcases (isSome_applyUpdate_iff c.ee m₁ u1 p).mp hp with hm1 | hrange
                    · exact isSome_applyUpdate_mono c.ee m₂ _ (hf.dom p hm1)
                    · rw [haddr1] at hrange
                      by_cases hchg : d₂.toNat.testBit 10 ≠ d₁.toNat.testBit 10 ∨
                          d₂.toNat.testBit 7 ≠ d₁.toNat.testBit 7
                      · have hdom2 : (m₂.get? p).isSome := by
                          have hchg' :
                              (readDesc (rawMemOf m₂) c.ee a).toNat.testBit 10 ≠
                                (readDesc (rawMemOf m₁) c.ee a).toNat.testBit 10 ∨
                              (readDesc (rawMemOf m₂) c.ee a).toNat.testBit 7 ≠
                                (readDesc (rawMemOf m₁) c.ee a).toNat.testBit 7 := by
                            rw [← hd1]; exact hchg
                          have h := hf.afDom a ha8 hchg' (p - a) (by omega)
                          rwa [show a + (p - a) = p by omega] at h
                        exact isSome_applyUpdate_mono c.ee m₂ _ hdom2
                      · have hchg1 : d₂.toNat.testBit 10 = d₁.toNat.testBit 10 :=
                          Classical.byContradiction fun hn => hchg (Or.inl hn)
                        have hchg2 : d₂.toNat.testBit 7 = d₁.toNat.testBit 7 :=
                          Classical.byContradiction fun hn => hchg (Or.inr hn)
                        have hd2eq : d₂ = d₁ := by
                          apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
                          by_cases hk : k < 64
                          · by_cases h7 : k = 7
                            · subst h7; exact hchg2
                            · by_cases h10 : k = 10
                              · subst h10; exact hchg1
                              · exact hbits k hk h7 h10
                          · have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d₁.isLt
                              (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ k)))
                            have h2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d₂.isLt
                              (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ k)))
                            rw [h1, h2]
                        rw [hd2eq, hu1]
                        exact (isSome_applyUpdate_iff c.ee m₂ u1 p).mpr
                          (Or.inr (haddr1.symm ▸ hrange))

/-- AF-only specialization of `translate_okResult_keep_of_flagStep` (zero `ha`/`hd` premise). -/
theorem translate_okResult_keep_of_afOnly (c : Cfg) {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)}
    (hf : AFOnlyFlagStep c.ee m₁ m₂) (acc : Access) (va : BitVec 64)
    {pa : Nat} {upd₁ : Option LeafUpdate}
    (hok : okResult (translate c (rawMemOf m₁) acc va) = some (pa, upd₁)) :
    (∃ upd₂, okResult (translate c (rawMemOf m₂) acc va) = some (pa, upd₂) ∧
      ∀ p, ((applyUpdate c.ee m₁ upd₁).get? p).isSome →
        ((applyUpdate c.ee m₂ upd₂).get? p).isSome) ∧
    fetchInstrGp (translate c (rawMemOf m₂) acc va) =
      fetchInstrGp (translate c (rawMemOf m₁) acc va) :=
  translate_okResult_keep_of_flagStep c hf.1 (Or.inr hf.2) acc va hok

/-! ## High-level preservation: `TablesPublic` and `FetchReady` across `FlagStep` -/

/-- `FlagStep` preserves `TablesPublic pubMem` whenever `cfgAt` is unchanged and all EL0 walks
share walk endianness `ee`. -/
theorem tablesPublic_of_flagStep {pubMem : Nat → Prop} {ee : Bool} {s₁ s₂ : State}
    (ht : TablesPublic pubMem s₁)
    (hcfg : ∀ va, cfgAt s₂ va = cfgAt s₁ va)
    (hee : ∀ va c, cfgAt s₁ va = some c → c.ee = ee)
    (hf : FlagStep ee s₁.mem s₂.mem) :
    TablesPublic pubMem s₂ := by
  intro va c acc hc a ha i hi
  have hc1 : cfgAt s₁ va = some c := (hcfg va).symm.trans hc
  have hce : c.ee = ee := hee va c hc1
  have hreads := translate_reads_eq_of_flagStep c (hce ▸ hf) acc va
  change a ∈ (translate c (rawMemOf s₂.mem) acc va).reads at ha
  rw [hreads] at ha
  exact ht va c acc hc1 a ha i hi

/-- `FetchReady pubMem` is preserved across any `WalkRegsEqHDE` register transition that keeps
`_PC`, `ifetchAcc`, and `InScope`, together with any `FlagStep` memory transition. -/
theorem fetchReady_of_flagStep {pubMem : Nat → Prop} {ee : Bool} {s₁ s₂ : State}
    (hF : FetchReady pubMem s₁)
    (hpc : s₂.regs._PC = s₁.regs._PC)
    (hw : WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs)
    (haccEq : ifetchAcc s₂ = ifetchAcc s₁)
    (hInPres : ∀ acc c,
      InScope { s₁ with regs := fetchInstrRegs s₁.regs none } s₁.regs._PC acc c →
      InScope { s₂ with regs := fetchInstrRegs s₂.regs none } s₂.regs._PC acc c)
    (hee : ∀ va c, cfgAt { s₁ with regs := fetchInstrRegs s₁.regs none } va = some c → c.ee = ee)
    (hf : FlagStep ee s₁.mem s₂.mem)
    (hguard : (∀ va c, cfgAt { s₁ with regs := fetchInstrRegs s₁.regs none } va = some c →
        c.ha = true ∧ c.hd = true) ∨
      ∀ a, a % 8 = 0 →
        (readDesc (rawMemOf s₂.mem) ee a).toNat.testBit 7 =
          (readDesc (rawMemOf s₁.mem) ee a).toNat.testBit 7) :
    FetchReady pubMem s₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hwN := WalkCongr.walkRegsEqHDE_fetchInstrRegs hw none
  have hcfgN : ∀ va, cfgAt { s₂ with regs := fetchInstrRegs s₂.regs none } va =
      cfgAt { s₁ with regs := fetchInstrRegs s₁.regs none } va := fun va =>
    (cfgAt_eq_of_walkRegsEqHDE hwN va).symm
  have htab2 : TablesPublic pubMem { s₂ with regs := fetchInstrRegs s₂.regs none } :=
    tablesPublic_of_flagStep hF.tables hcfgN hee hf
  have hp := hw.1.pstate
  have hfeat : s₁.regs.FeatureImpl = s₂.regs.FeatureImpl := hw.1.feat
  have hscr : s₁.regs.bank_BitVec_64 .SCR_EL3 = s₂.regs.bank_BitVec_64 .SCR_EL3 :=
    hw.1.b64 .SCR_EL3 (by decide)
  have hmd : s₁.regs.bank_BitVec_64 .MDSCR_EL1 = s₂.regs.bank_BitVec_64 .MDSCR_EL1 :=
    hw.1.b64 .MDSCR_EL1 (by decide)
  have htlb : s₁.regs.bank_Bool .__tlb_enabled = s₂.regs.bank_Bool .__tlb_enabled :=
    hw.1.bBool .__tlb_enabled (by decide)
  have hsecV : SecurityEncodingValid s₂.regs := by
    have h := hF.secValid
    unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 featureAt at h ⊢
    simpa only [← hfeat, ← hscr, Register.SCR_EL3, Regs.ref_BitVec_64] using h
  have hsec0 : security0 s₂.regs = .SS_NonSecure := by
    have hfa : ∀ f, featureAt s₂.regs f = featureAt s₁.regs f := fun f => by
      unfold featureAt; rw [hfeat]
    have hscr' : Register.SCR_EL3.get s₂.regs = Register.SCR_EL3.get s₁.regs := hscr.symm
    have h := hF.nonSecure
    unfold security0 nseNS effectiveSCR_EL3_NS rmeEL3 haveEL at h ⊢
    simp only [hfa, hscr']
    exact h
  refine {
    aligned := hpc ▸ hF.aligned
    a64 := by
      have h := congrArg ProcState.nRW hp
      simpa [publicPstate] using h.symm.trans hF.a64
    legal := by
      have h := congrArg ProcState.IL hp
      simpa [publicPstate] using h.symm.trans hF.legal
    el0 := by
      have h := congrArg ProcState.EL hp
      simpa [publicPstate] using h.symm.trans hF.el0
    no32 := by unfold noAArch32Above featureAt at *; rw [← hfeat]; exact hF.no32
    secValid := hsecV
    nonSecure := hsec0
    ssOff := by simpa [Register.MDSCR_EL1, Regs.ref_BitVec_64, hmd] using hF.ssOff
    mdeOff := by simpa [Register.MDSCR_EL1, Regs.ref_BitVec_64, hmd] using hF.mdeOff
    hdeOff := hw.2.1.symm.trans hF.hdeOff
    tlbOff := by simpa [Register.__tlb_enabled, Regs.ref_Bool, htlb] using hF.tlbOff
    rmeOff := by unfold featureAt at *; rw [← hfeat]; exact hF.rmeOff
    lse2On := by unfold featureAt at *; rw [← hfeat]; exact hF.lse2On
    tables := htab2
    inScope := by
      obtain ⟨acc, c, pa, upd₁, hacc, hif, hreg, hI, hok, hcode⟩ := hF.inScope
      have hce : c.ee = ee := hee s₁.regs._PC c hI.cfg
      have hgrC : (c.ha = true ∧ c.hd = true) ∨
          ∀ a, a % 8 = 0 →
            (readDesc (rawMemOf s₂.mem) c.ee a).toNat.testBit 7 =
              (readDesc (rawMemOf s₁.mem) c.ee a).toNat.testBit 7 :=
        hguard.elim (fun h => Or.inl (h s₁.regs._PC c hI.cfg))
          (fun h => Or.inr (hce ▸ h))
      obtain ⟨⟨upd₂, hok2, hdom2⟩, _⟩ :=
        translate_okResult_keep_of_flagStep c (hce ▸ hf) hgrC fetchAccess s₁.regs._PC hok
      refine ⟨acc, c, pa, upd₂, haccEq.trans hacc, hif, hreg, hInPres acc c hI,
        hpc ▸ hok2, fun i hi => ?_⟩
      obtain ⟨hmmio, hpub, hsome⟩ := hcode i hi
      exact ⟨hmmio, hpub, hdom2 (pa + i) hsome⟩ }

/-- Same-register specialization of `fetchReady_of_flagStep`: `FetchReady pubMem` is kept by any
AF-only `FlagStep` memory update (fetch/LDP hardware AF update) preserving `ifetchAcc`. -/
theorem fetchReady_of_afOnly_mem {pubMem : Nat → Prop} {ee : Bool} {s₁ s₂ : State}
    (hF : FetchReady pubMem s₁) (hregs : s₂.regs = s₁.regs)
    (haccEq : ifetchAcc s₂ = ifetchAcc s₁)
    (hee : ∀ va c, cfgAt { s₁ with regs := fetchInstrRegs s₁.regs none } va = some c → c.ee = ee)
    (hf : AFOnlyFlagStep ee s₁.mem s₂.mem) :
    FetchReady pubMem s₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  refine fetchReady_of_flagStep hF (congrArg Regs._PC hregs)
    (hregs ▸ WalkCongr.walkRegsEqHDE_refl s₁.regs) haccEq ?_ hee hf.1 (Or.inr hf.2)
  intro acc c hI
  have hce : c.ee = ee := hee s₁.regs._PC c hI.cfg
  have hreads := translate_reads_eq_of_flagStep c (hce ▸ hf.1) (accessOf acc true) s₁.regs._PC
  rw [congrArg Regs._PC hregs]
  exact IsaWitness.Std.Mem.Store.inScope_transport (hMF := instForArch) hI (congrArg (fetchInstrRegs · none) hregs)
    hreads hf.1.dom

end CertiFFI.Card.Rules.Release.TwoRun
