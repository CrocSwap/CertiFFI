/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Card.Rules.Release.TwoRun.TranslatePres
public import CertiFFI.Card.Tests.TwoRun.CycleFetchPairWitness
import IsaWitness.Release.Export.SveV1.Step
import CertiFFI.Card.Tests.State.W11.Fetch
import IsaWitness.ModelIface.Arch.Export.UserFetchDraw
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts

/-! Concrete access and dirty flag changes, including fetch preservation. -/
open IsaWitness.Release.TwoRun (AFOnlyFlagStep afOnlyFlagStep_applyUpdate_okResult fetchReady_of_afOnly_mem flagStep_applyUpdate_okResult testBit_readDesc_applyUpdate_hit translate_okResult_keep_of_flagStep)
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

/-! ## Concrete D2049 non-vacuity witnesses -/

private def witCfg (hd : Bool) : Cfg :=
  { regime := .Regime_EL20, tgx := .TGx_4KB, txsz := 16, tbi := false, tbid := false,
    epd := false, e0pd := false, hpd := false, ha := true, hd := hd, wxn := false, ee := false,
    oaBits := 48, lpa := false, ps52 := false, paMax52 := false, mair := 0xff#64, ttbr := 0#64,
    dcache := true, icache := true, contigFault := false, nTFault := false }

private def witByte (leaf : BitVec 64) (x : Nat) : BitVec 8 :=
  if x < 8 then BitVec.ofNat 8 ((0x1003#64 : BitVec 64).toNat >>> (8 * x))
  else if 0x1000 ≤ x ∧ x < 0x1008 then
    BitVec.ofNat 8 ((0x2003#64 : BitVec 64).toNat >>> (8 * (x - 0x1000)))
  else if 0x2000 ≤ x ∧ x < 0x2008 then
    BitVec.ofNat 8 ((0x3003#64 : BitVec 64).toNat >>> (8 * (x - 0x2000)))
  else if 0x3000 ≤ x ∧ x < 0x3008 then
    BitVec.ofNat 8 (leaf.toNat >>> (8 * (x - 0x3000)))
  else 0#8

private def witAddrs : List Nat :=
  List.range 8 ++ (List.range 8).map (0x1000 + ·) ++
    (List.range 8).map (0x2000 + ·) ++ (List.range 8).map (0x3000 + ·)

private def witTableMem (leaf : BitVec 64) : Std.ExtHashMap Nat (BitVec 8) :=
  witAddrs.foldl (fun m x => m.insert x (witByte leaf x)) ∅

private theorem witLookup_aux (f : Nat → BitVec 8) (x : Nat) (l : List Nat)
    (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (f j)) m).get? x =
      if x ∈ l then some (f x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

private theorem rawMemOf_witTableMem (leaf : BitVec 64) :
    rawMemOf (witTableMem leaf) = witByte leaf := by
  funext x
  change (witTableMem leaf).getD x 0 = witByte leaf x
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
    witTableMem, witLookup_aux, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
  split
  · rfl
  · rename_i h
    have hout : ¬(x < 8) ∧ ¬(0x1000 ≤ x ∧ x < 0x1008) ∧
        ¬(0x2000 ≤ x ∧ x < 0x2008) ∧ ¬(0x3000 ≤ x ∧ x < 0x3008) := by
      simp only [witAddrs, List.mem_append, List.mem_range, List.mem_map] at h
      refine ⟨fun h1 => h (Or.inl (Or.inl (Or.inl h1))),
        fun ⟨h1, h2⟩ => h (Or.inl (Or.inl (Or.inr ⟨x - 0x1000, by omega, by omega⟩))),
        fun ⟨h1, h2⟩ => h (Or.inl (Or.inr ⟨x - 0x2000, by omega, by omega⟩)),
        fun ⟨h1, h2⟩ => h (Or.inr ⟨x - 0x3000, by omega, by omega⟩)⟩
    simp [witByte, hout.1, hout.2.1, hout.2.2.1, hout.2.2.2]

private def okResProj (r : Option (Nat × Option LeafUpdate)) :
    Option (Nat × Option (Nat × BitVec 64 × BitVec 64)) :=
  r.map fun p => (p.1, p.2.map fun u => (u.addr, u.old, u.new))

private theorem okResProj_inj {a b : Option (Nat × Option LeafUpdate)}
    (h : okResProj a = okResProj b) : a = b := by
  cases a with
  | none => cases b <;> simp [okResProj] at h ⊢
  | some pa =>
    cases b with
    | none => simp [okResProj] at h
    | some pb =>
      rcases pa with ⟨p1, u1⟩; rcases pb with ⟨p2, u2⟩
      simp only [okResProj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hu⟩ := h
      cases u1 with
      | none => cases u2 <;> simp at hu ⊢
      | some x1 =>
        cases u2 with
        | none => simp at hu
        | some x2 =>
          cases x1; cases x2; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl, rfl⟩ := hu; rfl

/-- Concrete D2049 non-vacuity witness for `AFOnlyFlagStep` and `translate_okResult_keep_of_afOnly`:
4-level EL2&0 table with `HA = 1` and L3 leaf `0x203c3` (`AF = 0`), where `applyUpdate` actually
flips AF `0 → 1` (`upd₁.isSome`, `m₂ ≠ m₁`), satisfies `AFOnlyFlagStep`, and preserves `okResult`
at the exact same `pa = 0x20000` (with `upd₂ = none`). -/
theorem flagStep_af_flip_nonvacuous :
    ∃ (c : Cfg) (m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) (upd₁ : Option LeafUpdate),
      okResult (translate c (rawMemOf m₁) fetchAccess 0#64) = some (pa, upd₁) ∧
      upd₁.isSome = true ∧
      m₂ = applyUpdate c.ee m₁ upd₁ ∧
      m₂ ≠ m₁ ∧
      AFOnlyFlagStep c.ee m₁ m₂ ∧
      okResult (translate c (rawMemOf m₂) fetchAccess 0#64) = some (pa, none) := by
  let c := witCfg false
  let m₁ := witTableMem 0x203c3#64
  let u₁ : LeafUpdate := { addr := 0x3000, old := 0x203c3#64, new := 0x207c3#64 }
  let m₂ := applyUpdate false m₁ (some u₁)
  let s₁ : State := { CertiFFI.Card.Tests.State.W11.st with mem := m₁ }
  have hok1 : okResult (translate c (rawMemOf m₁) fetchAccess 0#64) =
      some (0x20000, some u₁) := by
    rw [rawMemOf_witTableMem]; exact okResProj_inj (by decide)
  have hne : m₂ ≠ m₁ := by
    intro heq
    have hrd := congrArg (fun m => readDesc (rawMemOf m) false 0x3000) heq
    have h1 : readDesc (rawMemOf m₁) false 0x3000 = 0x203c3#64 := by
      rw [rawMemOf_witTableMem]; rfl
    have h2 : readDesc (rawMemOf m₂) false 0x3000 = 0x207c3#64 :=
      testBit_readDesc_applyUpdate_hit false s₁ u₁
    rw [h1, h2] at hrd
    exact absurd hrd (by decide)
  have haf : AFOnlyFlagStep false m₁ m₂ :=
    afOnlyFlagStep_applyUpdate_okResult (s := s₁) (c₀ := c) (acc₀ := fetchAccess) (va₀ := 0#64)
      hok1 rfl
  have hm2 : rawMemOf m₂ = witByte 0x207c3#64 := by
    funext x
    by_cases hin : 0x3000 ≤ x ∧ x < 0x3008
    · have hj : x - 0x3000 < 8 := by omega
      have hhit :=
        applyUpdate_memOf_hit (ee := false) (s := s₁) (u := u₁) (j := x - 0x3000) hj
      have hx : 0x3000 + (x - 0x3000) = x := by omega
      change memOf { s₁ with mem := m₂ } x = witByte 0x207c3#64 x
      rw [← hx, hhit]
      simp [witByte, show ¬(0x3000 + (x - 0x3000) < 8) by omega,
        show ¬(0x1000 ≤ 0x3000 + (x - 0x3000) ∧ 0x3000 + (x - 0x3000) < 0x1008) by omega,
        show ¬(0x2000 ≤ 0x3000 + (x - 0x3000) ∧ 0x3000 + (x - 0x3000) < 0x2008) by omega,
        show 0x3000 ≤ 0x3000 + (x - 0x3000) ∧ 0x3000 + (x - 0x3000) < 0x3008 by omega, u₁]
    · have hne' := applyUpdate_memOf_ne (ee := false) (s := s₁) (u := u₁) (pa := x)
        (fun i hi heq => by dsimp only [u₁] at heq; exact hin ⟨by omega, by omega⟩)
      change memOf { s₁ with mem := m₂ } x = witByte 0x207c3#64 x
      rw [hne']; change rawMemOf m₁ x = _; rw [rawMemOf_witTableMem]
      simp [witByte, hin]
  have hok2 : okResult (translate c (rawMemOf m₂) fetchAccess 0#64) = some (0x20000, none) := by
    rw [hm2]; exact okResProj_inj (by decide)
  exact ⟨c, m₁, m₂, 0x20000, some u₁, hok1, rfl, rfl, hne, haf, hok2⟩

/-- Concrete D2049 non-vacuity witness for the `(HA ∧ HD)` / DBM branch of `FlagStep` and
`translate_okResult_keep_of_flagStep`: 4-level EL2&0 table with `HA = 1`, `HD = 1`, and L3 leaf
having `DBM = 1` (bit 51), `AP[2] = 1` (bit 7), `AF = 0` (bit 10) under a write access.
`applyUpdate` flips both AF `0 → 1` and AP[2] `1 → 0` (`upd₁.isSome`, `m₂ ≠ m₁`), and
`translate_okResult_keep_of_flagStep` (via `Or.inl ⟨rfl, rfl⟩`) keeps `pa = 0x20000`. -/
theorem flagStep_dbm_flip_nonvacuous :
    ∃ (c : Cfg) (acc : Access) (m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
        (upd₁ upd₂ : Option LeafUpdate),
      c.ha = true ∧ c.hd = true ∧
      okResult (translate c (rawMemOf m₁) acc 0#64) = some (pa, upd₁) ∧
      upd₁.isSome = true ∧
      m₂ = applyUpdate c.ee m₁ upd₁ ∧
      m₂ ≠ m₁ ∧
      FlagStep c.ee m₁ m₂ ∧
      okResult (translate c (rawMemOf m₂) acc 0#64) = some (pa, upd₂) := by
  let c := witCfg true
  let acc : Access := { fetch := false, read := false, write := true, aligned := true }
  let leaf0 : BitVec 64 := 0x00080000000203c3#64
  let leaf1 : BitVec 64 := 0x0008000000020743#64
  let m₁ := witTableMem leaf0
  let u₁ : LeafUpdate := { addr := 0x3000, old := leaf0, new := leaf1 }
  let m₂ := applyUpdate false m₁ (some u₁)
  let s₁ : State := { CertiFFI.Card.Tests.State.W11.st with mem := m₁ }
  have hok1 : okResult (translate c (rawMemOf m₁) acc 0#64) = some (0x20000, some u₁) := by
    rw [rawMemOf_witTableMem]; exact okResProj_inj (by decide)
  have hne : m₂ ≠ m₁ := by
    intro heq
    have hrd := congrArg (fun m => readDesc (rawMemOf m) false 0x3000) heq
    have h1 : readDesc (rawMemOf m₁) false 0x3000 = leaf0 := by
      rw [rawMemOf_witTableMem]; decide
    have h2 : readDesc (rawMemOf m₂) false 0x3000 = leaf1 :=
      testBit_readDesc_applyUpdate_hit false s₁ u₁
    rw [h1, h2] at hrd
    exact absurd hrd (by decide)
  have hfs : FlagStep false m₁ m₂ :=
    flagStep_applyUpdate_okResult (s := s₁) (c₀ := c) (acc₀ := acc) (va₀ := 0#64) hok1
  obtain ⟨⟨upd₂, hok2, _⟩, _⟩ :=
    translate_okResult_keep_of_flagStep c hfs (Or.inl ⟨rfl, rfl⟩) acc 0#64 hok1
  exact ⟨c, acc, m₁, m₂, 0x20000, some u₁, upd₂, rfl, rfl, hok1, rfl, rfl, hne, hfs, hok2⟩

/-- Concrete D2049 non-vacuity witness for `fetchReady_of_afOnly_mem` and `tablesPublic_of_flagStep`
at `W11.st`, flipping AF (bit 10) `0 → 1` on the 8-byte-aligned word at `0x3008` produces a
distinct memory (`s₂.mem ≠ s₁.mem`) satisfying `AFOnlyFlagStep` and preserving
`FetchReady (fun _ => True)` via `fetchReady_of_afOnly_mem`. -/
theorem fetchReady_of_afOnly_mem_nonvacuous :
    ∃ (ee : Bool) (s₁ s₂ : State),
      s₂.regs = s₁.regs ∧ s₂.mem ≠ s₁.mem ∧
      AFOnlyFlagStep ee s₁.mem s₂.mem ∧
      FetchReady (fun _ => True) s₁ ∧
      FetchReady (fun _ => True) s₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  let s₁ := CertiFFI.Card.Tests.State.W11.st
  have hF1 : FetchReady (fun _ => True) s₁ :=
    w11FetchLab_fetchReady s₁ ⟨rfl, rfl, s₁.regs._Z, rfl⟩
  obtain ⟨_, c0, _, _, _, _, _, hI0, _, _⟩ := hF1.inScope
  let u : LeafUpdate := { addr := 0x3008, old := 0#64, new := 1#64 <<< 10 }
  let s₂ : State := { s₁ with mem := applyUpdate c0.ee s₁.mem (some u) }
  have hread_hit : readDesc (rawMemOf s₂.mem) c0.ee 0x3008 = 1#64 <<< 10 :=
    testBit_readDesc_applyUpdate_hit c0.ee s₁ u
  have hread_old : readDesc (rawMemOf s₁.mem) c0.ee 0x3008 = 0#64 := by
    have hm := CertiFFI.Card.Tests.State.W11.mem
    change readDesc (memOf s₁) c0.ee 0x3008 = 0#64
    rw [hm]; cases c0.ee <;> rfl
  have hne : s₂.mem ≠ s₁.mem := by
    intro heq
    have hrd := congrArg (fun m => readDesc (rawMemOf m) c0.ee 0x3008) heq
    rw [hread_hit, hread_old] at hrd
    exact absurd hrd (by decide)
  have haf : AFOnlyFlagStep c0.ee s₁.mem s₂.mem := by
    have hread_ne : ∀ a, a % 8 = 0 → a ≠ 0x3008 →
        readDesc (rawMemOf s₂.mem) c0.ee a = readDesc (rawMemOf s₁.mem) c0.ee a := fun a ha hne =>
      readDesc_applyUpdate_ne (ee := c0.ee) (ee' := c0.ee) (s := s₁) (u := u) ha (by decide) hne
    refine ⟨⟨fun a ha => isSome_applyUpdate_mono c0.ee s₁.mem (some u) ha,
      fun a ha k hk h7 h10 => ?_, fun a ha h10 => ?_, fun a ha h7 => ?_,
      fun a ha hne7 => ?_, fun a ha hne10 j hj => ?_⟩, fun a ha => ?_⟩
    · by_cases heq : a = 0x3008
      · subst heq; rw [hread_hit, hread_old]
        have hall : ∀ m : Fin 64, m.val ≠ 10 → Nat.testBit 1024 m.val = false := by decide
        simpa using hall ⟨k, hk⟩ h10
      · rw [hread_ne a ha heq]
    · by_cases heq : a = 0x3008
      · subst heq; rw [hread_hit]; decide
      · rw [hread_ne a ha heq]; exact h10
    · by_cases heq : a = 0x3008
      · subst heq; rw [hread_hit]; decide
      · rw [hread_ne a ha heq]; exact h7
    · by_cases heq : a = 0x3008
      · subst heq; rw [hread_hit, hread_old] at hne7; exact absurd rfl hne7
      · rw [hread_ne a ha heq] at hne7; exact absurd rfl hne7
    · by_cases heq : a = 0x3008
      · subst heq
        exact (isSome_applyUpdate_iff c0.ee s₁.mem u (0x3008 + j)).mpr
          (Or.inr ⟨by dsimp only [u]; omega, by dsimp only [u]; omega⟩)
      · rw [hread_ne a ha heq] at hne10
        exact hne10.elim (fun h1 => absurd rfl h1) (fun h2 => absurd rfl h2)
    · by_cases heq : a = 0x3008
      · subst heq; rw [hread_hit, hread_old]; decide
      · rw [hread_ne a ha heq]
  have haccEq : ifetchAcc s₂ = ifetchAcc s₁ := by
    obtain ⟨c0', acc0, run0, _, _⟩ := CertiFFI.Card.Tests.State.W11.fetch
    have hI0' : InScope s₁ s₁.regs._PC acc0 c0' := by cases run0.tr <;> assumption
    exact IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory.ifetchAcc_of_same_draw hI0' rfl rfl rfl
  have hee : ∀ va c, cfgAt { s₁ with regs := fetchInstrRegs s₁.regs none } va = some c →
      c.ee = c0.ee := fun va c hcfg =>
    (IsaWitness.Export.C3.cfgAtSharedWalkControls _ va s₁.regs._PC c c0 hcfg hI0.cfg).2.1
  exact ⟨c0.ee, s₁, s₂, rfl, hne, haf, hF1, fetchReady_of_afOnly_mem hF1 rfl haccEq hee haf⟩

end CertiFFI.Card.Rules.Release.TwoRun
