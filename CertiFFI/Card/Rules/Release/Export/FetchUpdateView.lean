/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.SvcCycle
public import CertiFFI.Card.Rules.Release.TwoRun.TranslatePres
public import CertiFFI.Card.Rules.Release.Export.ReadReadyView
public import IsaWitness.ModelIface.Arch.Export.C3
public import CertiFFI.Card.Rules.Release.Export.SvebSiteMem

/-! Consequences of a fetch descriptor update for the card's view and
memory ranges. The instruction and its actual update come from IsaWitness. -/
open IsaWitness.Release.Export.FlagSteps (FlagStep rawMemOf)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.SvcCycle
open CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.Export.FlagSteps.FlagStep
namespace CertiFFI.Card.Rules.Release.Export.FetchUpdateView
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Release IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.User.Entry
open IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.Export.UserSvcObserver
open IsaWitness.Release.TwoRun CertiFFI.Card.Rules.Release.Export.ReadReadyView
set_option autoImplicit false

/-! ## Part 2: `FlagStep` / `AFOnlyFlagStep` corollaries & view/range preservation -/

/-- Corollary: any fetch-walk hardware update yields `FlagStep`. -/
theorem flagStep_of_fetchUpdate {s v : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {va₀ : BitVec 64}
    (hmem : ∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        va₀).alts, v.mem = Translate.applyUpdate c.ee s.mem alt.update) :
    FlagStep c.ee s.mem v.mem := by
  obtain ⟨alt, halt, hv⟩ := hmem
  rw [hv]
  exact flagStep_applyUpdate halt

/-- Corollary: any fetch-walk hardware update (`acc.write = false`) yields `AFOnlyFlagStep`. -/
theorem afOnlyFlagStep_of_fetchUpdate {s v : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {va₀ : BitVec 64}
    (hwr : acc.write = false)
    (hmem : ∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        va₀).alts, v.mem = Translate.applyUpdate c.ee s.mem alt.update) :
    AFOnlyFlagStep c.ee s.mem v.mem := by
  obtain ⟨alt, halt, hv⟩ := hmem
  rw [hv]
  exact afOnlyFlagStep_applyUpdate halt (by simp [Translate.accessOf, hwr])

/-- **`el0FetchPA?` preservation** (same PA, hence `isSome` preserved): feeds `ResidentX` and
`RangeOK.fetch`. -/
theorem el0FetchPA?_eq_of_afOnly {s v : State} {va₀ : BitVec 64} {c : Translate.Cfg}
    (hc₀ : cfgAt s va₀ = some c) (hcfg : ∀ va, cfgAt v va = cfgAt s va)
    (haf : AFOnlyFlagStep c.ee s.mem v.mem)
    {x : BitVec 64} (hf : (el0FetchPA? s x).isSome) :
    el0FetchPA? v x = el0FetchPA? s x := by
  rcases hcx : cfgAt s x with _ | c'
  · unfold el0FetchPA? at hf; simp [hcx] at hf
  rcases hok : okResult (translate c' (memOf s) fetchAccess x) with _ | ⟨pa, upd₁⟩
  · unfold el0FetchPA? at hf; rw [hcx] at hf
    change ((okResult (translate c' (memOf s) fetchAccess x)).bind (fun p => some p.1)).isSome =
      true at hf
    rw [hok] at hf; cases hf
  obtain ⟨-, hee, -, -⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls s va₀ x c c' hc₀ hcx
  obtain ⟨⟨upd₂, hok₂, -⟩, -⟩ :=
    translate_okResult_keep_of_afOnly c' (hee ▸ haf) fetchAccess x hok
  unfold el0FetchPA?
  rw [hcfg x, hcx]
  change (okResult (translate c' (rawMemOf v.mem) fetchAccess x)).bind (fun p => some p.1) =
    (okResult (translate c' (memOf s) fetchAccess x)).bind (fun p => some p.1)
  rw [hok₂, hok]; rfl

/-- **`el0ReadPA?` preservation** (same PA, hence `isSome` preserved). -/
theorem el0ReadPA?_eq_of_afOnly {s v : State} {va₀ : BitVec 64} {c : Translate.Cfg}
    (hc₀ : cfgAt s va₀ = some c) (hcfg : ∀ va, cfgAt v va = cfgAt s va)
    (haf : AFOnlyFlagStep c.ee s.mem v.mem)
    {x : BitVec 64} (hr : (el0ReadPA? s x).isSome) :
    el0ReadPA? v x = el0ReadPA? s x := by
  rcases hcx : cfgAt s x with _ | c'
  · unfold el0ReadPA? at hr; simp [hcx] at hr
  rcases hok : okResult (translate c' (memOf s) readAccess x) with _ | ⟨pa, upd₁⟩
  · unfold el0ReadPA? at hr; simp [hcx, hok] at hr
  obtain ⟨-, hee, -, -⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls s va₀ x c c' hc₀ hcx
  obtain ⟨⟨upd₂, hok₂, -⟩, -⟩ :=
    translate_okResult_keep_of_afOnly c' (hee ▸ haf) readAccess x hok
  unfold el0ReadPA?
  rw [hcfg x, hcx]
  change (okResult (translate c' (rawMemOf v.mem) readAccess x)).bind (fun p => some p.1) =
    (okResult (translate c' (memOf s) readAccess x)).bind (fun p => some p.1)
  rw [hok₂, hok]; rfl

/-- **`el0Write?` preservation** (same PA, hence `isSome` preserved): feeds `RangeOK.write`. -/
theorem el0Write?_keep_of_afOnly {s v : State} {va₀ : BitVec 64} {c : Translate.Cfg}
    (hc₀ : cfgAt s va₀ = some c) (hcfg : ∀ va, cfgAt v va = cfgAt s va)
    (haf : AFOnlyFlagStep c.ee s.mem v.mem)
    {x : BitVec 64} {pa : Nat} {upd₁ : Option LeafUpdate}
    (hw : el0Write? s x = some (pa, upd₁)) :
    ∃ upd₂, el0Write? v x = some (pa, upd₂) := by
  let accW : Translate.Access := ⟨false, false, true, true⟩
  rcases hcx : cfgAt s x with _ | c'
  · unfold el0Write? at hw; simp [hcx] at hw
  have hok : okResult (translate c' (memOf s) accW x) = some (pa, upd₁) := by
    unfold el0Write? at hw; rw [hcx] at hw; exact hw
  obtain ⟨-, hee, -, -⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls s va₀ x c c' hc₀ hcx
  obtain ⟨⟨upd₂, hok₂, -⟩, -⟩ :=
    translate_okResult_keep_of_afOnly c' (hee ▸ haf) accW x hok
  refine ⟨upd₂, ?_⟩
  unfold el0Write?
  rw [hcfg x, hcx]
  exact hok₂

/-! ### `NormalLeaf` preservation (`RangeOK.leaf`) -/

private theorem field_eq_of_bits {x y hi lo : Nat} (hlo : lo ≤ hi) (hhi : hi < 64)
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k)
    (hskip : ∀ k, lo ≤ k → k ≤ hi → k ≠ 7 ∧ k ≠ 10) :
    Translate.field x hi lo = Translate.field y hi lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold Translate.field
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi' : i < hi + 1 - lo
  · simp only [hi', decide_true, Bool.true_and]
    have h710 := hskip (lo + i) (by omega) (by omega)
    exact h (lo + i) (by omega) h710.1 h710.2
  · simp only [hi', decide_false, Bool.false_and]

private theorem attrs_eq_of_bits (c : Translate.Cfg) (acc : Translate.Access) {x y : Nat}
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k) :
    c.attrs acc x = c.attrs acc y := by
  unfold Translate.Cfg.attrs; dsimp only
  rw [field_eq_of_bits (by omega) (by omega) h (fun _ _ _ => by omega),
      field_eq_of_bits (by omega) (by omega) h (fun _ _ _ => by omega)]

private theorem nextTable_eq_of_bits (c : Translate.Cfg) {x y : Nat}
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k) :
    c.nextTable x = c.nextTable y := by
  unfold Translate.Cfg.nextTable
  have h1 : field x 47 12 = field y 47 12 :=
    field_eq_of_bits (by omega) (by omega) h (fun _ _ _ => by omega)
  have h2 : field x 47 14 = field y 47 14 :=
    field_eq_of_bits (by omega) (by omega) h (fun _ _ _ => by omega)
  have h3 : field x 47 16 = field y 47 16 :=
    field_eq_of_bits (by omega) (by omega) h (fun _ _ _ => by omega)
  have h4 : field x 15 12 = field y 15 12 :=
    field_eq_of_bits (by omega) (by omega) h (fun _ _ _ => by omega)
  cases c.tgx <;> simp only [granuleBits, isG64, h1, h2, h3, h4] <;> rfl

private theorem add_eq_of_bits (t : TablePerms) {x y : Nat}
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k) :
    t.add x = t.add y := by
  unfold TablePerms.add
  rw [field_eq_of_bits (by omega) (by omega) h (fun _ _ _ => by omega),
      h 60 (by decide) (by decide) (by decide),
      h 59 (by decide) (by decide) (by decide)]

private theorem leafBase_eq_of_bits (c : Translate.Cfg) (level : Nat) {x y : Nat}
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k) :
    c.leafBase level x = c.leafBase level y := by
  unfold Translate.Cfg.leafBase
  have h11 : field x 15 12 = field y 15 12 :=
    field_eq_of_bits (by omega) (by omega) h (fun _ _ _ => by omega)
  have hlsb : ∀ g l, 12 ≤ granuleBits g + stride g * (3 - l) := by
    intro g l; cases g <;> simp [granuleBits, stride] <;> omega
  have hfe : field x 47 (granuleBits c.tgx + stride c.tgx * (3 - level)) =
      field y 47 (granuleBits c.tgx + stride c.tgx * (3 - level)) := by
    by_cases hle : granuleBits c.tgx + stride c.tgx * (3 - level) ≤ 47
    · exact field_eq_of_bits hle (by omega) h (fun k hk _ => by
        have := hlsb c.tgx level; omega)
    · unfold Translate.field
      rw [show 47 + 1 - (granuleBits c.tgx + stride c.tgx * (3 - level)) = 0 by omega]
      simp only [Nat.pow_zero, Nat.mod_one]
  dsimp only
  rw [hfe, h11]

private theorem outputAddr_eq_of_bits (c : Translate.Cfg) (level : Nat) (va : BitVec 64)
    {x y : Nat} (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k) :
    c.outputAddr level (c.leafBase level x) x va =
      c.outputAddr level (c.leafBase level y) y va := by
  unfold Translate.Cfg.outputAddr
  have hctg : c.contiguous level x = c.contiguous level y := by
    unfold Translate.Cfg.contiguous; rw [h 52 (by decide) (by decide) (by decide)]
  dsimp only
  rw [leafBase_eq_of_bits c level h, hctg]

private theorem walkFrom_ok_fwd_of_flagStep (c : Translate.Cfg)
    {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)} (hf : FlagStep c.ee m₁ m₂) (va : BitVec 64) :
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
      have hnt := nextTable_eq_of_bits c hbits
      have hadd := add_eq_of_bits t hbits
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
          exact walkFrom_ok_fwd_of_flagStep c hf va fuel (level + 1) (c.nextTable d1.toNat)
            (if c.hpd = true then t else t.add d1.toNat) (nextTable_mod8 c _) lvl a d₁ tp h
        · rw [ite_eq_right h1] at h
          rw [ite_eq_right (by change (d2.toNat.testBit 1 && level != 3) ≠ true; rwa [hb1])]
          have hblk : (d2.toNat.testBit 1 || c.blockOK level) =
              (d1.toNat.testBit 1 || c.blockOK level) := by rw [hb1]
          have hctg : c.contiguous level d2.toNat = c.contiguous level d1.toNat := by
            unfold Cfg.contiguous; rw [hbits 52 (by decide) (by decide) (by decide)]
          have h16 : d2.toNat.testBit 16 = d1.toNat.testBit 16 :=
            hbits 16 (by decide) (by decide) (by decide)
          have hoa := outputAddr_eq_of_bits c level va hbits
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
                    have haf2 : (!d2.toNat.testBit 10 && !c.ha) ≠ true := by
                      intro h2
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
                      have h1f : d1.toNat.testBit 10 = false := by
                        cases e : d1.toNat.testBit 10
                        · rfl
                        · exact absurd (hf.afMono _ ha8 e) (by rw [h2.1]; decide)
                      exact haf (by simp [h1f, h2.2])
                    rw [ite_eq_right haf2]
                    cases h
                    exact ⟨ha8, rfl, rfl⟩
          · cases h

/-- **`NormalLeaf` preservation** (`RangeOK.leaf`): on any EL0-readable VA
(`(el0ReadPA? s x).isSome`),
`FlagStep` preserves `NormalLeaf` because hardware AF/DBM updates only change bits 7 and 10, leaving
`AttrIndx` bits `[4:2]` intact. -/
theorem normalLeaf_keep_of_flagStep {s v : State} {va₀ : BitVec 64} {c : Translate.Cfg}
    (hc₀ : cfgAt s va₀ = some c) (hcfg : ∀ va, cfgAt v va = cfgAt s va)
    (hf : FlagStep c.ee s.mem v.mem)
    {x : BitVec 64} (hr : (el0ReadPA? s x).isSome) (hn : NormalLeaf s x) :
    NormalLeaf v x := by
  intro c' hcv level a d₂ t₂ hleaf
  have hcs : cfgAt s x = some c' := (hcfg x).symm.trans hcv
  obtain ⟨-, hee, -, -⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls s va₀ x c c' hc₀ hcs
  have hf' : FlagStep c'.ee s.mem v.mem := hee ▸ hf
  have hnot : (c'.epd || c'.vaOutOfRange readAccess x || c'.e0pd) ≠ true := by
    intro ht
    unfold el0ReadPA? at hr; rw [hcs] at hr
    change ((okResult (translate c' (memOf s) readAccess x)).bind (fun p => some p.1)).isSome =
      true at hr
    unfold translate at hr; rw [ite_eq_left ht] at hr; simp [okResult] at hr
  have hok1 : ∃ lvl1 a1 d1 t1,
      (c'.walkFrom (rawMemOf s.mem) x 4 c'.startLevel c'.tableBase0 {}).2 =
        .ok (lvl1, a1, d1, t1) := by
    unfold el0ReadPA? at hr; rw [hcs] at hr
    change ((okResult (translate c' (memOf s) readAccess x)).bind (fun p => some p.1)).isSome =
      true at hr
    unfold translate at hr; rw [ite_eq_right hnot] at hr
    cases hw1 : c'.walkFrom (memOf s) x 4 c'.startLevel c'.tableBase0 {} with
    | mk r1 w1 =>
      rw [hw1] at hr
      cases w1 with
      | error e => simp [okResult] at hr
      | ok q =>
        rcases q with ⟨lvl1, a1, d1, t1⟩
        refine ⟨lvl1, a1, d1, t1, ?_⟩
        change (c'.walkFrom (memOf s) x 4 c'.startLevel c'.tableBase0 {}).2 = _; rw [hw1]
  obtain ⟨lvl1, a1, d1, t1, hw1⟩ := hok1
  obtain ⟨ha8, hd1, hw2⟩ := walkFrom_ok_fwd_of_flagStep c' hf' x 4 c'.startLevel c'.tableBase0 {}
    (tableBase0_mod8 c') lvl1 a1 d1 t1 hw1
  have hleaf1 : (translate c' (memOf s) readAccess x).leaf = some (lvl1, a1, d1, t1) := by
    unfold translate; rw [ite_eq_right hnot]
    cases h : c'.walkFrom (memOf s) x 4 c'.startLevel c'.tableBase0 {} with
    | mk r w =>
      change (c'.walkFrom (memOf s) x 4 c'.startLevel c'.tableBase0 {}).2 = _ at hw1
      rw [h] at hw1; dsimp only at hw1; rw [hw1]
  have hleaf2 : (translate c' (memOf v) readAccess x).leaf =
      some (lvl1, a1, readDesc (rawMemOf v.mem) c'.ee a1, t1) := by
    unfold translate; rw [ite_eq_right hnot]
    cases h : c'.walkFrom (memOf v) x 4 c'.startLevel c'.tableBase0 {} with
    | mk r w =>
      change (c'.walkFrom (memOf v) x 4 c'.startLevel c'.tableBase0 {}).2 = _ at hw2
      rw [h] at hw2; dsimp only at hw2; rw [hw2]
  have heq := Option.some.inj (hleaf.symm.trans hleaf2)
  cases heq
  have hdev1 := hn c' hcs level a d1 t₂ hleaf1
  have hattrs : c'.attrs readAccess (readDesc (rawMemOf v.mem) c'.ee a).toNat =
      c'.attrs readAccess d1.toNat := by
    rw [hd1]; exact attrs_eq_of_bits c' readAccess (hf'.bits a ha8)
  rw [hattrs]
  exact hdev1

/-! ### Walk reads and `BackedRam` preservation (`RangeOK.walks` / `FetchBackedOn`) -/

/-- `FlagStep` preserves the descriptor read set of every walk at every VA. -/
theorem walkReads_eq_of_flagStep {s v : State} {va₀ : BitVec 64} {c : Translate.Cfg}
    (hc₀ : cfgAt s va₀ = some c) (hf : FlagStep c.ee s.mem v.mem)
    {x : BitVec 64} {c' : Translate.Cfg} (hcs : cfgAt s x = some c') (acc' : Translate.Access) :
    (translate c' (memOf v) acc' x).reads = (translate c' (memOf s) acc' x).reads := by
  obtain ⟨-, hee, -, -⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls s va₀ x c c' hc₀ hcs
  exact translate_reads_eq_of_flagStep c' (hee ▸ hf) acc' x

/-- `FlagStep` preserves `BackedRam` at every physical address (domain preserved, `isMMIO`
state-independent). -/
theorem backedRam_keep_of_flagStep {s v : State} {ee : Bool}
    (hf : FlagStep ee s.mem v.mem) {p : Nat} (hb : BackedRam s p) :
    BackedRam v p :=
  ⟨hf.dom p hb.1, hb.2⟩

/-- **`RangeOK.walks` / `FetchBackedOn` preservation**: if every descriptor read by `translate` at
`x` is `BackedRam s`, then every descriptor read at `x` in `v` is `BackedRam v`. -/
theorem walkBacked_keep_of_flagStep {s v : State} {va₀ : BitVec 64} {c : Translate.Cfg}
    (hc₀ : cfgAt s va₀ = some c) (hf : FlagStep c.ee s.mem v.mem)
    {x : BitVec 64} {c' : Translate.Cfg} (hcs : cfgAt s x = some c') (acc' : Translate.Access)
    (hb : ∀ a ∈ (translate c' (memOf s) acc' x).reads, ∀ i < 8, BackedRam s (a + i)) :
    ∀ a ∈ (translate c' (memOf v) acc' x).reads, ∀ i < 8, BackedRam v (a + i) := by
  intro a ha i hi
  rw [walkReads_eq_of_flagStep hc₀ hf hcs acc'] at ha
  exact backedRam_keep_of_flagStep hf (hb a ha i hi)

/-! ### Physical memory agreement on EL0-writable and EL0-readable addresses -/

private theorem applyUpdate_get?_ne_of_outside (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) (pa : Nat)
    (hout : ∀ lu, u = some lu → ∀ i < 8, lu.addr + i ≠ pa) :
    (applyUpdate ee m u).get? pa = m.get? pa := by
  cases u with
  | none => rfl
  | some lu =>
    unfold applyUpdate
    have hfold : ∀ (l : List Nat) (acc : Std.ExtHashMap Nat (BitVec 8)),
        (∀ i ∈ l, lu.addr + i ≠ pa) →
        (l.foldl (fun a i =>
          let sh := 8 * if ee then 7 - i else i
          a.insert (lu.addr + i) (BitVec.ofNat 8 (lu.new.toNat >>> sh))) acc).get? pa =
          acc.get? pa := by
      intro l
      induction l with
      | nil => intro acc _; rfl
      | cons i tl ih =>
        intro acc hl
        simp only [List.foldl_cons]
        rw [ih _ (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
        simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]
        rw [ite_eq_right (hl i List.mem_cons_self)]
    exact hfold (List.range 8) m (fun i hi => hout lu rfl i (List.mem_range.mp hi))

private theorem walkFrom_ok_in_reads_mod8 (c : Translate.Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms), base % 8 = 0 →
      ∀ (lv a : Nat) (d : BitVec 64) (t' : TablePerms),
        (c.walkFrom m va fuel level base t).2 = .ok (lv, a, d, t') →
        a ∈ (c.walkFrom m va fuel level base t).1 ∧ a % 8 = 0
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, level, base, t, hb, lv, a, d, t', h => by
    unfold Cfg.walkFrom at h ⊢; dsimp only at h ⊢
    split at h
    · cases h
    · rename_i h1; rw [ite_eq_right h1]
      split at h
      · cases h
      · rename_i h2; rw [ite_eq_right h2]
        split at h
        · rename_i h3; rw [ite_eq_left h3]
          have ⟨hm, h8⟩ := walkFrom_ok_in_reads_mod8 c m va fuel (level + 1) (c.nextTable _) _
            (nextTable_mod8 c _) lv a d t' h
          exact ⟨List.mem_cons_of_mem _ hm, h8⟩
        · rename_i h3; rw [ite_eq_right h3]
          split at h
          · rename_i h4; rw [ite_eq_left h4]
            split at h
            · cases h
            · rename_i h5; rw [ite_eq_right h5]
              split at h
              · cases h
              · rename_i h6; rw [ite_eq_right h6]
                split at h
                · cases h
                · rename_i h7; rw [ite_eq_right h7]
                  split at h
                  · cases h
                  · rename_i h8; rw [ite_eq_right h8]
                    cases h
                    exact ⟨List.mem_cons_self, descAddr_mod8 c level base va hb⟩
          · cases h

private theorem leafUpdate_addr {a : Nat} {d : BitVec 64} {af db : Bool} {lu : LeafUpdate}
    (h : leafUpdate a d af db = some lu) : lu.addr = a := by
  unfold leafUpdate at h
  dsimp only at h
  by_cases hne : ((if db = true then
      (if af = true then d ||| 1#64 <<< 10 else d) &&& ~~~(1#64 <<< 7)
      else if af = true then d ||| 1#64 <<< 10 else d) != d) = true
  · rw [ite_eq_left hne] at h; cases h; rfl
  · rw [ite_eq_right hne] at h; cases h

private theorem alt_update_in_reads_mod8 (c : Translate.Cfg) (m : PhysMem) (acc : Translate.Access)
    (va : BitVec 64) {alt : Translate.Alt}
    (halt : alt ∈ (translate c m acc va).alts) {lu : LeafUpdate} (hlu : alt.update = some lu) :
    lu.addr ∈ (translate c m acc va).reads ∧ lu.addr % 8 = 0 := by
  unfold translate at halt ⊢
  split at halt
  · simp at halt; subst halt; cases hlu
  · rename_i hnot
    rw [ite_eq_right hnot]
    cases hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with
    | mk reads w =>
      rw [hw] at halt
      cases w with
      | error e => simp at halt; subst halt; cases hlu
      | ok q =>
        rcases q with ⟨lv, a, d, t⟩
        dsimp only at halt ⊢
        have hok : (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).2 = .ok (lv, a, d, t) := by
          rw [hw]
        have ⟨ha_mem, ha_mod⟩ :=
          walkFrom_ok_in_reads_mod8 c m va 4 c.startLevel c.tableBase0 {}
            (tableBase0_mod8 c) lv a d t hok
        rw [hw] at ha_mem
        have haddr : lu.addr = a := by
          have hfl : ∀ (k : FaultKind), alt ∈
              ((if c.ha && !d.toNat.testBit 10 then [false, true] else [false]).flatMap fun af =>
                (if k == FaultKind.alignment && (c.dbmWritable d.toNat && acc.write) then
                  [false, true] else [false]).map fun db =>
                  { outcome := Outcome.fault k lv, update := leafUpdate a d af db : Alt }) →
              lu.addr = a := by
            intro k hm
            simp only [List.mem_flatMap, List.mem_map] at hm
            obtain ⟨af, _, db, _, heq⟩ := hm
            subst heq
            exact leafUpdate_addr hlu
          split at halt
          · exact hfl _ halt
          · split at halt
            · rcases List.mem_append.mp halt with hm | hm
              · exact hfl _ hm
              · simp only [List.mem_singleton] at hm; subst hm; exact leafUpdate_addr hlu
            · by_cases hp : (if acc.fetch = true then !(c.el0Perms t d.toNat).x
                  else acc.read && !(c.el0Perms t d.toNat).r ||
                    acc.write && !(c.el0Perms t d.toNat).w) = true
              · rw [ite_eq_left hp] at halt; exact hfl _ halt
              · rw [ite_eq_right hp] at halt
                simp only [List.mem_singleton] at halt; subst halt; exact leafUpdate_addr hlu
        rw [haddr]
        exact ⟨ha_mem, ha_mod⟩

/-- **Doug's `tablesProtected` half**: on any EL0-writable PA (`el0Write? s x = some (pa, u)`),
`DataMemoryBacked.tablesProtected` guarantees `v.mem.get? pa = s.mem.get? pa` across any fetch-walk
hardware update. -/
theorem mem_get?_eq_of_writable_fetchUpdate {s v : State} {va₀ : BitVec 64} {c : Translate.Cfg}
    {acc : AccessDescriptor}
    (hDB : DataMemoryBacked s) (hc₀ : cfgAt s va₀ = some c)
    (hmem : ∃ alt ∈ (translate c (memOf s) (accessOf acc true) va₀).alts,
      v.mem = applyUpdate c.ee s.mem alt.update)
    {x : BitVec 64} {pa : Nat} {uw : Option LeafUpdate} (hw : el0Write? s x = some (pa, uw)) :
    v.mem.get? pa = s.mem.get? pa := by
  obtain ⟨altF, haltF, hv⟩ := hmem
  rw [hv]
  apply applyUpdate_get?_ne_of_outside
  intro lu hlu i hi heq
  obtain ⟨hlu_rd, hmod⟩ := alt_update_in_reads_mod8 c (memOf s) (accessOf acc true) va₀ haltF hlu
  unfold el0Write? at hw
  rcases hcx : cfgAt s x with _ | cx
  · rw [hcx] at hw; cases hw
  rw [hcx] at hw
  simp only [Option.bind_eq_bind, Option.bind_some] at hw
  let accW : Translate.Access := ⟨false, false, true, true⟩
  have hok : okResult (translate cx (memOf s) accW x) = some (pa, uw) := hw
  unfold okResult at hok
  split at hok
  · rename_i p attrs ng gp u halts
    have hp : p = pa := (Prod.mk.inj (Option.some.inj hok)).1
    subst p
    have hmemW : (⟨.ok pa attrs ng gp, u⟩ : Translate.Alt) ∈ (translate cx (memOf s) accW x).alts :=
      by rw [halts]; exact List.mem_singleton_self _
    have htp := hDB.tablesProtected x cx hcx accW rfl rfl _ hmemW pa attrs ng gp rfl
      va₀ c hc₀ (accessOf acc true) lu.addr hlu_rd
    have hsame : pageBase (lu.addr + 7) = pageBase pa := by
      unfold pageBase; omega
    exact htp.1 hsame
  · cases hok

/-- **`ReadDescDisjoint` physical memory agreement**: on any EL0-readable PA (`el0ReadPA? s x =
some pa`), `ReadDescDisjoint s` guarantees `v.mem.get? pa = s.mem.get? pa` across any fetch-walk
hardware update whose PC `va₀` is in range for `readAccess` (e.g. `(el0ReadPA? s va₀).isSome` or
`c.vaOutOfRange readAccess va₀ = false`). -/
theorem mem_get?_eq_of_readDisj_fetchUpdate {s v : State} {va₀ : BitVec 64} {c : Translate.Cfg}
    {acc : AccessDescriptor}
    (hRD : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) (hc₀ : cfgAt s va₀ = some c)
    (hrng : c.vaOutOfRange readAccess va₀ = false)
    (hmem : ∃ alt ∈ (translate c (memOf s) (accessOf acc true) va₀).alts,
      v.mem = applyUpdate c.ee s.mem alt.update)
    {x : BitVec 64} {pa : Nat} (hr : el0ReadPA? s x = some pa) :
    v.mem.get? pa = s.mem.get? pa := by
  obtain ⟨altF, haltF, hv⟩ := hmem
  rw [hv]
  apply applyUpdate_get?_ne_of_outside
  intro lu hlu i hi heq
  obtain ⟨hlu_rd, _⟩ := alt_update_in_reads_mod8 c (memOf s) (accessOf acc true) va₀ haltF hlu
  have hrd_eq : (translate c (memOf s) (accessOf acc true) va₀).reads =
      (translate c (memOf s) readAccess va₀).reads := by
    unfold translate at hlu_rd ⊢
    split at hlu_rd
    · simp at hlu_rd
    · rename_i hnot
      rw [ite_eq_right hnot]
      have hr2 : (c.epd || c.vaOutOfRange readAccess va₀ || c.e0pd) = false := by
        simp only [Bool.or_eq_true, not_or] at hnot
        have h1 : c.epd = false := by cases e : c.epd <;> simp_all
        have h2 : c.e0pd = false := by cases e : c.e0pd <;> simp_all
        simp [h1, h2, hrng]
      rw [hr2]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases c.walkFrom (memOf s) va₀ 4 c.startLevel c.tableBase0 {} with
      | mk r w => cases w <;> rfl
  rw [hrd_eq] at hlu_rd
  exact hRD x va₀ c pa hc₀ hr lu.addr hlu_rd i hi heq.symm

/-- **`el0ReadByte?` preservation** (`RangeOK.read`): under `ReadDescDisjoint s`, every mapped
EL0-readable byte has the exact same value in `v` as in `s` across any fetch-walk hardware AF
update. -/
theorem el0ReadByte?_eq_of_readDisj_fetchUpdate {s v : State} {va₀ : BitVec 64}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (hRD : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) (hc₀ : cfgAt s va₀ = some c)
    (hcfg : ∀ va, cfgAt v va = cfgAt s va) (hwr : acc.write = false)
    (hrng : c.vaOutOfRange readAccess va₀ = false)
    (hmem : ∃ alt ∈ (translate c (memOf s) (accessOf acc true) va₀).alts,
      v.mem = applyUpdate c.ee s.mem alt.update)
    {x : BitVec 64} (hb : (el0ReadByte? s x).isSome) :
    el0ReadByte? v x = el0ReadByte? s x := by
  have hf := flagStep_of_fetchUpdate hmem
  have haf := afOnlyFlagStep_of_fetchUpdate hwr hmem
  rcases hcx : cfgAt s x with _ | cx
  · unfold el0ReadByte? at hb; simp [hcx] at hb
  rcases hok : okResult (translate cx (memOf s) readAccess x) with _ | ⟨pa, upd₁⟩
  · unfold el0ReadByte? at hb; simp [hcx, hok] at hb
  obtain ⟨-, hee, -, -⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls s va₀ x c cx hc₀ hcx
  obtain ⟨⟨upd₂, hok₂, -⟩, -⟩ :=
    translate_okResult_keep_of_afOnly cx (hee ▸ haf) readAccess x hok
  have hrpa : el0ReadPA? s x = some pa := by
    unfold el0ReadPA?; rw [hcx]; simp [hok]
  have hget : v.mem.get? pa = s.mem.get? pa :=
    mem_get?_eq_of_readDisj_fetchUpdate hRD hc₀ hrng hmem hrpa
  have hpa_ne1 : ∀ lu, upd₁ = some lu → ∀ i < 8, lu.addr + i ≠ pa := by
    intro lu hlu i hi heq
    have hok' := hok
    unfold okResult at hok'
    split at hok'
    · rename_i p attrs ng gp u halts
      have hu : u = upd₁ := (Prod.mk.inj (Option.some.inj hok')).2
      subst hu
      have hmemR : (⟨.ok p attrs ng gp, u⟩ : Translate.Alt) ∈
          (translate cx (memOf s) readAccess x).alts := by
        rw [halts]; exact List.mem_singleton_self _
      have ⟨hrd, _⟩ := alt_update_in_reads_mod8 cx (memOf s) readAccess x hmemR hlu
      exact hRD x x cx pa hcx hrpa lu.addr hrd i hi heq.symm
    · cases hok'
  have hpa_ne2 : ∀ lu, upd₂ = some lu → ∀ i < 8, lu.addr + i ≠ pa := by
    intro lu hlu i hi heq
    have hok2' := hok₂
    unfold okResult at hok2'
    split at hok2'
    · rename_i p attrs ng gp u halts
      have hu : u = upd₂ := (Prod.mk.inj (Option.some.inj hok2')).2
      subst hu
      have hmemR : (⟨.ok p attrs ng gp, u⟩ : Translate.Alt) ∈
          (translate cx (memOf v) readAccess x).alts := by
        change _ ∈ (translate cx (rawMemOf v.mem) readAccess x).alts
        rw [halts]; exact List.mem_singleton_self _
      have ⟨hrd2, _⟩ := alt_update_in_reads_mod8 cx (memOf v) readAccess x hmemR hlu
      rw [walkReads_eq_of_flagStep hc₀ hf hcx readAccess] at hrd2
      exact hRD x x cx pa hcx hrpa lu.addr hrd2 i hi heq.symm
    · cases hok2'
  unfold el0ReadByte?
  rw [hcfg x, hcx]
  change (okResult (translate cx (rawMemOf v.mem) readAccess x)).bind
      (fun p => (need !isMMIO p.1).bind fun _ => (applyUpdate cx.ee v.mem p.2).get? p.1) =
    (okResult (translate cx (memOf s) readAccess x)).bind
      (fun p => (need !isMMIO p.1).bind fun _ => (applyUpdate cx.ee s.mem p.2).get? p.1)
  rw [hok₂, hok]
  dsimp only [Option.bind]
  rw [applyUpdate_get?_ne_of_outside cx.ee v.mem upd₂ pa hpa_ne2,
      applyUpdate_get?_ne_of_outside cx.ee s.mem upd₁ pa hpa_ne1, hget]

end CertiFFI.Card.Rules.Release.Export.FetchUpdateView
