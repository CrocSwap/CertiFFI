/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.Export.SvebFetchLeaf
public import CertiFFI.Card.Rules.Release.Export.CodeFetchView
public import CertiFFI.Card.Rules.Release.Export.WordRunOfCode
public import CertiFFI.Card.Execution.Cycle.Export.MemFetch
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.ModelIface.Step.Export.UserReadByte

/-!
# `Release.Export.SvebCodeLeaf`: the card's code-leaf invariant (D2376 V3a-3c-2, sve-b)

`CodeLeafOK base u`: at every one of a 35-word line's word addresses `base + 4j`, the EL0 fetch
translation (under any configuration `cfgAt` gives there) has no residual, and if it succeeds,
its 4 physical bytes are not MMIO and are present in `u.mem`. It is residency-free: it says
nothing when the fetch faults (a migrated or reclaimed code page). It is what
`S3RebuildR.NextWordFactsR.hcfg` needs at the next word.

* `codeLeafOK_of_code`: at an entry, from every line word's bytes being EL0-readable and
  EL0-fetchable (`CodeFetchView.CodeAtPC`) and read/descriptor separation (`ReadDescDisjoint`).
  Per byte: the fetch lane's PA is the read PA (`okResult_fetch_read`); the read's leaf update
  writes a descriptor its walk reads (`upd_addr_mem_reads`), which `ReadDescDisjoint` keeps off
  the byte, so the byte the read view returns after the update is the byte in `u.mem`
  (`applyUpdate_get?_outside`).
* `codeLeafOK_of_taken`: kept along a `TakenInv` run whose configuration is kept at the line's
  words (`SvebFetchLeaf.fetchLeaf_of_taken`, 3c-1).
-/

@[expose] public section
open CertiFFI.Card.Rules.Release.Export.SvebFetchLeaf
open CertiFFI.Card.Rules.Release.Export.WordRunOfCode
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.UserView

namespace CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
set_option autoImplicit false

/-- The line's word `j` address. -/
abbrev lineVA (base : BitVec 64) (j : Nat) : BitVec 64 := base + BitVec.ofNat 64 (4 * j)

/-- **The code-leaf invariant** (residency-free): at each of the line's 35 words, the EL0 fetch
translation has no residual, and a successful fetch reaches 4 non-MMIO bytes present in `u.mem`. -/
def CodeLeafOK (base : BitVec 64) (u : State) : Prop :=
  ∀ j, j < 35 → ∀ c, cfgAt u (lineVA base j) = some c →
    (translate c (memOf u) ⟨true, false, false, true⟩ (lineVA base j)).residuals = [] ∧
    ∀ pa up, okResult (translate c (memOf u) ⟨true, false, false, true⟩ (lineVA base j)) =
        some (pa, up) →
      ∀ i, i < 4 → isMMIO (pa + i) = false ∧ (u.mem.get? (pa + i)).isSome

section Entry
variable [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]

/-- An EL0-readable byte at `x` (configuration `c`): its read PA is not MMIO, and, when the read
walks' descriptors are kept off read PAs (`ReadDescDisjoint`), it is present in `u.mem`. -/
private theorem read_present {u : State} {x : BitVec 64} {c : Cfg} {b : BitVec 8}
    (hc : cfgAt u x = some c) (hD : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (hr : el0ReadByte? u x = some b) :
    ∃ pr ur, okResult (translate c (memOf u) ⟨false, true, false, true⟩ x) = some (pr, ur) ∧
      isMMIO pr = false ∧ (u.mem.get? pr).isSome := by
  unfold el0ReadByte? at hr
  rcases hok : okResult (translate c (memOf u) ⟨false, true, false, true⟩ x) with _ | ⟨pr, ur⟩
  · simp [hc, hok] at hr
  simp only [hc, hok, Option.bind_eq_bind, Option.bind_some] at hr
  cases hm : isMMIO pr
  · refine ⟨pr, ur, rfl, hm, ?_⟩
    simp only [hm, Bool.not_false, need, ↓reduceIte, Option.bind_some] at hr
    have hpa : el0ReadPA? u x = some pr := by
      unfold el0ReadPA?
      simp only [hc, hok, Option.bind_eq_bind, Option.bind_some]
      rfl
    have out : OutsideLeafWrite ur pr := by
      intro U hU k hk heq
      subst hU
      have hmem := IsaWitness.Std.Leak.FlatCore.upd_addr_mem_reads c (memOf u)
        ⟨false, true, false, true⟩ x hok
      exact hD x x c pr hc hpa U.addr hmem k hk heq.symm
    have e := IsaWitness.ModelIface.Arch.S3Straddle.Facts.applyUpdate_get?_outside
      (hMF := inferInstance) c.ee u.mem ur pr out
    rw [_root_.Std.ExtHashMap.get?_eq_getElem?, ← e, ← _root_.Std.ExtHashMap.get?_eq_getElem?]
    revert hr
    cases (applyUpdate c.ee u.mem ur).get? pr <;> simp
  · simp [hm, need] at hr

variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]

/-- **`CodeLeafOK` at an entry**: every line word's 4 bytes EL0-readable and EL0-fetchable, and
read/descriptor separation, with the line 4-aligned and below `2^55`. -/
theorem codeLeafOK_of_code (base : BitVec 64) (u : State) (hal : base.toNat % 4 = 0)
    (hno : base.toNat + 140 ≤ 2 ^ 55)
    (hC : ∀ j, j < 35 → ∃ b0 b1 b2 b3,
      IsaWitness.Release.Export.CodeFetchView.CodeAtPC u (lineVA base j) b0 b1 b2 b3)
    (hD : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u) : CodeLeafOK base u := by
  intro j hj c hc
  have hva : (lineVA base j).toNat % 4 = 0 := by
    rw [lineVA, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 4 * j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 4 * j < 2 ^ 64 by omega)]
    omega
  obtain ⟨b0, b1, b2, b3, r0, r1, r2, r3, x0, -, -, -⟩ := hC j hj
  have hrd : ∀ i, i < 4 → ∃ b, el0ReadByte? u (lineVA base j + BitVec.ofNat 64 i) = some b := by
    intro i hi
    rcases i with _ | _ | _ | _ | i
    · refine ⟨b0, ?_⟩
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact r0
    · exact ⟨b1, r1⟩
    · exact ⟨b2, r2⟩
    · exact ⟨b3, r3⟩
    · omega
  unfold el0FetchPA? at x0
  have hex : ∃ y, okResult (translate c (memOf u) fetchAccess (lineVA base j)) = some y := by
    cases h : okResult (translate c (memOf u) fetchAccess (lineVA base j)) with
    | none =>
      have h' : okResult (translate c (memOf u) ⟨true, false, false, true⟩ (lineVA base j)) =
          none := h
      simp [hc, h'] at x0
    | some y => exact ⟨y, rfl⟩
  obtain ⟨y, hf⟩ := hex
  refine ⟨CertiFFI.Card.Rules.Release.Export.WordRunOfCode.residuals_nil_of_fetch_ok _ _ _ hf, ?_⟩
  intro pa up hok i hi
  obtain ⟨hcl, hokl⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts.fetchWord_translateLane u _ c hc
      hva pa up hok i hi
  obtain ⟨b, hb⟩ := hrd i hi
  obtain ⟨pr, ur, hread, hm, hp⟩ := read_present hcl hD hb
  obtain ⟨rfl, -⟩ :=
    IsaWitness.Cycle.Proof.User.Translation.okResult_fetch_read c (memOf u) _ hokl hread
  exact ⟨hm, hp⟩

end Entry

/-- **`CodeLeafOK` is kept along a `TakenInv` run** whose configuration is kept at the line's
words (3c-1's `fetchLeaf_of_taken` at each word). -/
theorem codeLeafOK_of_taken [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {base : BitVec 64} {s e : State} (ti : Cycle.TakenInv s e)
    (hcfg : ∀ j, j < 35 → cfgAt e (lineVA base j) = cfgAt s (lineVA base j))
    (h : CodeLeafOK base s) : CodeLeafOK base e := by
  intro j hj c hc
  rw [hcfg j hj] at hc
  obtain ⟨r, b⟩ := h j hj c hc
  exact CertiFFI.Card.Rules.Release.Export.SvebFetchLeaf.fetchLeaf_of_taken ti hc r b

end CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
