/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.CodeFetchView
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord

/-!
# `Release.Export.WordRunOfCode`: word and fetch premises from the card's code facts (S3Rebuild R4)

At a state `u` whose PC holds four EL0-readable, EL0-executable code bytes (`CodeAtPC`, D4a; from
the card's `CodeAt (abiView u)` via `codeAtPC_of_codeAt`), the per-pc cycle-start premises hold:

* `FetchTranslationOutcome u pc c acc` (`.mapped`): the fetch translation's one alternative reaches
  four backed, non-MMIO bytes;
* `residuals = []`: proved; a successful fetch has no instruction-Device or fault-AF residual;
* `WordPremises357S canon inv u c acc`: every successful alternative reads `codeWord b0 b1 b2 b3`,
  so the word premises are the per-word facts of that word (kernel decides over the card's words).

Register and configuration facts at `u` (`ifetchAcc`, `InScope`, `MemPremises`, PC alignment) and
the fetch PA bound are hypotheses: S3Rebuild R1 supplies them from the cycle frame. The bound
`hpa` (fetch PA + 4 < 2^56) follows from the configuration's `c.oaBits < 56` (`hpa_of_oa`, via
`okLeaf_pa_lt_oa`: an ok walk leaf has `pa < 2^c.oaBits`). `CodeAtPC` asks the code bytes
to be EL0-readable as well as executable: execute-only code pages are out of scope. `_full` asks
`FEAT_LS64 = false`, a chip feature for the card's ledger (with `FEAT_LSE2`, `FEAT_MTE2`).
-/

open IsaWitness.Release.Export.Assumptions (WordPremises357S)
@[expose] public noncomputable section
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Execution.Assumptions
namespace CertiFFI.Card.Rules.Release.Export.WordRunOfCode
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Release IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- A successful fetch translation has no residual (`translate`, Spec.lean: residuals come only
from instruction-Device memory and from faults that may also set AF). -/
theorem residuals_nil_of_fetch_ok (c : Cfg) (m : PhysMem) (va : BitVec 64)
    {x : Nat × Option LeafUpdate} (h : okResult (translate c m fetchAccess va) = some x) :
    (translate c m fetchAccess va).residuals = [] := by
  unfold translate at h ⊢
  split
  · rfl
  rename_i hcfg
  simp only [hcfg] at h
  rcases hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with
      ⟨reads, _ | ⟨level, a, d, t⟩⟩ <;> simp only [hw] at h ⊢
  cases hx : (c.el0Perms t d.toNat).x <;>
    cases hdev : (c.attrs fetchAccess d.toNat).device <;>
    cases hha : c.ha <;> cases hb : d.toNat.testBit 10 <;>
    simp_all [okResult, fetchAccess]

/-- A byte the EL0 fetch returns is at a non-MMIO physical address. -/
theorem notMMIO_of_fetchByte {u : State} {x : BitVec 64} {c : Cfg} {p : Nat}
    {up : Option LeafUpdate} {b : BitVec 8} (hc : cfgAt u x = some c)
    (hok : okResult (translate c (memOf u) fetchAccess x) = some (p, up))
    (hb : el0FetchByte? u x = some b) : isMMIO p = false := by
  unfold el0FetchByte? at hb
  simp only [hc, hok, Option.bind_eq_bind, Option.bind_some] at hb
  cases hm : isMMIO p
  · rfl
  · simp [hm, need] at hb

/-- A walk leaf passed the output-address-size check for its output address. -/
theorem walkFrom_ok_oa (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms) (l a : Nat) (d : BitVec 64) (t' : TablePerms),
      (c.walkFrom m va fuel level base t).2 = .ok (l, a, d, t') →
        c.oaOutOfRange (c.outputAddr l (c.leafBase l d.toNat) d.toNat va) = false
  | 0, level, base, t, l, a, d, t', h => by simp only [Cfg.walkFrom, reduceCtorEq] at h
  | fuel + 1, level, base, t, l, a, d, t', h => by
    simp only [Cfg.walkFrom] at h
    split at h
    · simp only [reduceCtorEq] at h
    · revert h
      generalize readDesc m c.ee (c.descAddr level base va) = d0
      intro h
      by_cases e1 : (!d0.toNat.testBit 0) = true
      · simp only [e1, ↓reduceIte, reduceCtorEq] at h
      · by_cases e2 : (d0.toNat.testBit 1 && level != 3) = true
        · simp only [e1, e2, ↓reduceIte, Bool.false_eq_true] at h
          exact walkFrom_ok_oa c m va fuel _ _ _ l a d t' h
        · simp only [e1, e2, ↓reduceIte, Bool.false_eq_true] at h
          by_cases e3 : (d0.toNat.testBit 1 || c.blockOK level) = true
          · simp only [e3, ↓reduceIte] at h
            split at h
            · simp only [reduceCtorEq] at h
            split at h
            · simp only [reduceCtorEq] at h
            split at h
            · simp only [reduceCtorEq] at h
            rename_i hoor
            split at h <;> simp only [reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl, -⟩ := h
            simpa using hoor
          · simp only [e3, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at h

/-- **`okLeaf_pa_lt_oa`.** A successful EL0 fetch translation's PA is below `2 ^ c.oaBits`
(when `c.oaBits < 56`, the walk's output-address-size check is live). -/
theorem okLeaf_pa_lt_oa (c : Cfg) (m : PhysMem) (va : BitVec 64) {pa : Nat}
    {up : Option LeafUpdate} (hoa : c.oaBits < 56)
    (h : okResult (translate c m fetchAccess va) = some (pa, up)) : pa < 2 ^ c.oaBits := by
  unfold translate at h
  split at h
  · simp [okResult] at h
  rcases hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with
      ⟨reads, _ | ⟨level, a, d, t⟩⟩ <;> simp only [hw] at h
  · simp [okResult] at h
  have hno := walkFrom_ok_oa c m va 4 c.startLevel c.tableBase0 {} level a d t (by rw [hw])
  have hpa : pa = c.outputAddr level (c.leafBase level d.toNat) d.toNat va := by
    cases hx : (c.el0Perms t d.toNat).x <;>
      cases hdev : (c.attrs fetchAccess d.toNat).device <;>
      cases hha : c.ha <;> cases hb : d.toNat.testBit 10 <;>
      simp_all [okResult, fetchAccess]
  subst hpa
  unfold Cfg.oaOutOfRange at hno
  simp only [hoa, decide_true, Bool.true_and, bne_eq_false_iff_eq] at hno
  rw [Nat.shiftRight_eq_div_pow] at hno
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hno

/-- R4's fetch PA bound `hpa` from the configuration's output address size. -/
theorem hpa_of_oa {c : Cfg} {u : State} (hoa : c.oaBits < 56) :
    ∀ pa up, okResult (translate c (memOf u) fetchAccess u.regs._PC) = some (pa, up) →
      pa + 4 < 2 ^ 56 := by
  intro pa up h
  have h1 := okLeaf_pa_lt_oa c (memOf u) u.regs._PC hoa h
  have h2 : 2 ^ c.oaBits ≤ 2 ^ 55 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : (2 : Nat) ^ 56 = 2 * 2 ^ 55 := by rw [Nat.pow_succ, Nat.mul_comm]
  omega

section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
variable [hFW : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]

/-- **R4, fetch side.** The code bytes at the PC give the mapped fetch outcome, no residual, and
the word every successful alternative reads. -/
theorem fetchRun_of_code {u : State} {c : Cfg} {acc : AccessDescriptor} {b0 b1 b2 b3 : BitVec 8}
    (hacc : ifetchAcc u = some acc) (hscope : InScope u u.regs._PC acc c)
    (hmem : Mem.Store.MemPremises u) (hal : u.regs._PC.toNat % 4 = 0)
    (hpa : ∀ pa up, okResult (translate c (memOf u) fetchAccess u.regs._PC) = some (pa, up) →
      pa + 4 < 2 ^ 56)
    (hcode : CodeAtPC u u.regs._PC b0 b1 b2 b3) :
    FetchTranslationOutcome u u.regs._PC c acc ∧
      (translate c (memOf u) (accessOf acc true) u.regs._PC).residuals = [] ∧
      ∀ alt ∈ (translate c (memOf u) (accessOf acc true) u.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          readWordLE (applyUpdate c.ee u.mem alt.update) pa = codeWord b0 b1 b2 b3 := by
  have hfw := fetchWord_of_code hcode
  have hacc' : accessOf acc true = fetchAccess := hF.ifetchAcc_access hacc
  obtain ⟨pa, up, _, _, _, _, hok, _, g0, g1, g2, g3, _⟩ :=
    hFW.fetchWord_physBytes u _ c hscope.cfg hal _ hfw
  obtain ⟨at', nG, gp, halts⟩ := hFW.okResult_singleton _ _ _ hok
  have hbyte : ∀ i < 4, ∃ b, el0FetchByte? u (u.regs._PC + BitVec.ofNat 64 i) = some b := by
    obtain ⟨r0, r1, r2, r3, x0, x1, x2, x3⟩ := hcode
    intro i hi
    rcases i with _ | _ | _ | _ | i
    · refine ⟨b0, ?_⟩
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact fetchByte_of_read r0 x0
    · exact ⟨b1, fetchByte_of_read r1 x1⟩
    · exact ⟨b2, fetchByte_of_read r2 x2⟩
    · exact ⟨b3, fetchByte_of_read r3 x3⟩
    · omega
  have mmio : ∀ i < 4, isMMIO (pa + i) = false := by
    intro i hi
    obtain ⟨hci, hoki⟩ := hFW.fetchWord_translateLane u _ c hscope.cfg hal pa up hok i hi
    obtain ⟨b, hb⟩ := hbyte i hi
    exact notMMIO_of_fetchByte hci hoki hb
  have backed : ∀ i < 4, ((applyUpdate c.ee u.mem up).get? (pa + i)).isSome := by
    intro i hi
    rcases i with _ | _ | _ | _ | i
    · show ((applyUpdate c.ee u.mem up).get? (pa + 0)).isSome = true
      rw [Nat.add_zero, g0]; rfl
    · show ((applyUpdate c.ee u.mem up).get? (pa + 1)).isSome = true
      rw [g1]; rfl
    · show ((applyUpdate c.ee u.mem up).get? (pa + 2)).isSome = true
      rw [g2]; rfl
    · show ((applyUpdate c.ee u.mem up).get? (pa + 3)).isSome = true
      rw [g3]; rfl
    · omega
  have hword : readWordLE (applyUpdate c.ee u.mem up) pa = codeWord b0 b1 b2 b3 :=
    Option.some.inj ((hF.fetchWord_readWordLE u _ c pa up hscope.cfg hal hok mmio backed).symm.trans
      hfw)
  refine ⟨.mapped hscope hmem ?_, ?_, ?_⟩
  · intro alt hm
    rw [hacc', halts, List.mem_singleton] at hm
    subst hm
    exact ⟨pa, at', nG, gp, rfl, mmio, hpa pa up hok, backed⟩
  · rw [hacc']
    exact residuals_nil_of_fetch_ok _ _ _ hok
  · intro alt hm pa' a g p ho
    rw [hacc', halts, List.mem_singleton] at hm
    subst hm
    simp only [Outcome.ok.injEq] at ho
    obtain ⟨rfl, -⟩ := ho
    exact hword


/-- **R4.** The word and per-pc run premises at `u` from the code bytes at its PC and the per-word
facts of `w = codeWord b0 b1 b2 b3`. -/
theorem wordRun_of_code {canon inv : InventoryWitnesses} {u : State} {c : Cfg}
    {acc : AccessDescriptor} {b0 b1 b2 b3 : BitVec 8}
    (hacc : ifetchAcc u = some acc) (hscope : InScope u u.regs._PC acc c)
    (hmem : Mem.Store.MemPremises u) (hal : u.regs._PC.toNat % 4 = 0)
    (hpa : ∀ pa up, okResult (translate c (memOf u) fetchAccess u.regs._PC) = some (pa, up) →
      pa + 4 < 2 ^ 56)
    (hcode : CodeAtPC u u.regs._PC b0 b1 b2 b3)
    (hcls : ∃ k, classifyForm (codeWord b0 b1 b2 b3) = some k ∧ (inv k).isSome)
    (hldxp : LdxpOverlap128Word (codeWord b0 b1 b2 b3) = false)
    (himp : ImpDefSysWord (codeWord b0 b1 b2 b3) = false)
    (hesb : EsbWord (codeWord b0 b1 b2 b3) = false)
    (h357 : WordOK357S (codeWord b0 b1 b2 b3))
    (hls : featureAt u.regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none)
    (hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w → canon f = some w) :
    WordPremises357S canon inv u c acc ∧ ifetchAcc u = some acc ∧
      FetchTranslationOutcome u u.regs._PC c acc ∧
      (translate c (memOf u) (accessOf acc true) u.regs._PC).residuals = [] := by
  obtain ⟨tr, res, hw⟩ := fetchRun_of_code hacc hscope hmem hal hpa hcode
  obtain ⟨k, hk, hi⟩ := hcls
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, hls, hcanon⟩, ?_⟩, hacc, tr, res⟩
  all_goals
    intro alt ha pa a g p hok
    rw [hw alt ha pa a g p hok]
  · intro f hf
    rw [hk] at hf
    cases hf
    exact hi
  · rw [hk]; exact nofun
  · exact hldxp
  · exact himp
  · intro h; rw [hesb] at h; cases h
  · exact h357

/-- **R4, assembler shape** (`fullInventory`, S3Rebuild R5): the configuration `c`, `acc` at `u`
exist with the fetch premises (from R1), so the word and per-pc run premises hold. -/
theorem wordRun_of_code_full {u : State} {b0 b1 b2 b3 : BitVec 8}
    (hcfg : ∃ (c : Cfg) (acc : AccessDescriptor), ifetchAcc u = some acc ∧
      InScope u u.regs._PC acc c ∧
      ∀ pa up, okResult (translate c (memOf u) fetchAccess u.regs._PC) = some (pa, up) →
        pa + 4 < 2 ^ 56)
    (hmem : Mem.Store.MemPremises u) (hal : u.regs._PC.toNat % 4 = 0)
    (hcode : CodeAtPC u u.regs._PC b0 b1 b2 b3)
    (hcls : ∃ k, classifyForm (codeWord b0 b1 b2 b3) = some k ∧
      (IsaWitness.Release.Export.FormInventory.fullInventory k).isSome)
    (hldxp : LdxpOverlap128Word (codeWord b0 b1 b2 b3) = false)
    (himp : ImpDefSysWord (codeWord b0 b1 b2 b3) = false)
    (hesb : EsbWord (codeWord b0 b1 b2 b3) = false)
    (h357 : WordOK357S (codeWord b0 b1 b2 b3))
    (hls64 : featureAt u.regs .FEAT_LS64 = false) :
    ∃ (c : Cfg) (acc : AccessDescriptor),
      WordPremises357S IsaWitness.Release.Export.FormInventory.fullInventory
        IsaWitness.Release.Export.FormInventory.fullInventory u c acc ∧
      ifetchAcc u = some acc ∧ FetchTranslationOutcome u u.regs._PC c acc ∧
      (translate c (memOf u) (accessOf acc true) u.regs._PC).residuals = [] := by
  obtain ⟨c, acc, hacc, hscope, hpa⟩ := hcfg
  exact ⟨c, acc, wordRun_of_code hacc hscope hmem hal hpa hcode hcls hldxp himp hesb h357
    (fun h => by rw [hls64] at h; cases h) (fun _ _ h => h)⟩

end

end CertiFFI.Card.Rules.Release.Export.WordRunOfCode
