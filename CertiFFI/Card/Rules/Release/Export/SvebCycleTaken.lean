/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Cycle.Export.SveV1.V

/-!
# The card's view across a body cycle: flag-only memory change and fetchability (example V3)

`cycle_taken`: an in-scope user cycle from a `Start` changes memory, in two hops (the fetch to
`sX`, then execute and end to `seeReset t`), only as `TakenInv` allows, with the translation
configuration kept. It is `S3RebuildMem.next_dataBacked`'s argument, exported.

`fetchPA_of_taken`: an EL0-fetchable address stays EL0-fetchable along `TakenInv` with the
configuration kept. The walk reaches the same leaf, with the descriptor changed only by a
`DescStep` (AF; AP[2] only on a `dbmWritable` leaf). `Cfg.el0Perms` clears the effective AP[2] of
a `dbmWritable` leaf (`AArch64_S1ApplyOutputPerms`), so the EL0 permissions are unchanged
(`perms_step`), and so are the attributes. The walk relation is `S3V2.TakenInv`'s, restated
privately as in `SvebLeafFlags`, whose file is unchanged.
-/

open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.SvebCycleTaken
set_option autoImplicit false


private theorem field_congr_bits' {x y hi lo : Nat}
    (h : ∀ k, lo ≤ k → k ≤ hi → y.testBit k = x.testBit k) :
    field y hi lo = field x hi lo := by
  unfold field
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hk : k < hi + 1 - lo
  · simp only [hk, decide_true, Bool.true_and]; exact h (lo + k) (by omega) (by omega)
  · simp only [hk, decide_false, Bool.false_and]

private theorem granuleBits_ge' (g : TGx) : 12 ≤ granuleBits g := by
  cases g <;> decide

private theorem fo_field {d d' : BitVec 64} (h : FlagsOnly d d') (hi lo : Nat)
    (hk : ∀ k, lo ≤ k → k ≤ hi → k ≠ 7 ∧ k ≠ 10) :
    field d'.toNat hi lo = field d.toNat hi lo :=
  field_congr_bits' fun k h1 h2 => h k (hk k h1 h2).1 (hk k h1 h2).2

private theorem fo_nextTable {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d') :
    c.nextTable d'.toNat = c.nextTable d.toNat := by
  have := granuleBits_ge' c.tgx
  unfold Translate.Cfg.nextTable; dsimp only
  rw [fo_field h 47 (granuleBits c.tgx) (fun k _ _ => by omega),
      fo_field h 15 12 (fun k _ _ => by omega)]

private theorem fo_leafBase {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d')
    (level : Nat) :
    c.leafBase level d'.toNat = c.leafBase level d.toNat := by
  have := granuleBits_ge' c.tgx
  unfold Translate.Cfg.leafBase; dsimp only
  rw [fo_field h 47 _ (fun k _ _ => by omega), fo_field h 15 12 (fun k _ _ => by omega)]

private theorem fo_contiguous {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d')
    (level : Nat) :
    c.contiguous level d'.toNat = c.contiguous level d.toNat := by
  unfold Translate.Cfg.contiguous; rw [h 52 (by omega) (by omega)]

private theorem fo_outputAddr {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d')
    (level : Nat) (va : BitVec 64) :
    c.outputAddr level (c.leafBase level d'.toNat) d'.toNat va =
      c.outputAddr level (c.leafBase level d.toNat) d.toNat va := by
  unfold Translate.Cfg.outputAddr; rw [fo_leafBase h level, fo_contiguous h level]

private theorem fo_add {d d' : BitVec 64} (h : FlagsOnly d d') (t : TablePerms) :
    t.add d'.toNat = t.add d.toNat := by
  unfold TablePerms.add
  rw [fo_field h 62 61 (fun k _ _ => by omega), h 60 (by omega) (by omega),
      h 59 (by omega) (by omega)]

private theorem fo_attrs {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d')
    (acc : Access) :
    c.attrs acc d'.toNat = c.attrs acc d.toNat := by
  unfold Translate.Cfg.attrs
  rw [fo_field h 4 2 (fun k _ _ => by omega), fo_field h 9 8 (fun k _ _ => by omega)]

private def WalkRel' (c : Translate.Cfg)
    (p p' : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)) : Prop :=
  p'.1 = p.1 ∧
  ((∃ e, p.2 = .error e ∧ p'.2 = .error e) ∨
   (∃ l a d d' t, p.2 = .ok (l, a, d, t) ∧ p'.2 = .ok (l, a, d', t) ∧ Cycle.DescStep c d d'))

private theorem walkRel_err' (c : Translate.Cfg) (r : List Nat) (e : FaultKind × Nat) :
    WalkRel' c (r, .error e) (r, .error e) := ⟨rfl, .inl ⟨e, rfl, rfl⟩⟩

private theorem walkRel_cons' {c : Translate.Cfg}
    {p p' : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)}
    (a : Nat) (h : WalkRel' c p p') :
    WalkRel' c (a :: p.1, p.2) (a :: p'.1, p'.2) := ⟨by simp only [h.1], h.2⟩

private theorem walkFrom_flags' (c : Translate.Cfg) (m m' : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms),
      (∀ y ∈ (c.walkFrom m va fuel level base t).1,
        Cycle.DescStep c (readDesc m c.ee y) (readDesc m' c.ee y)) →
      WalkRel' c (c.walkFrom m va fuel level base t) (c.walkFrom m' va fuel level base t)
  | 0, _, _, _, _ => by simp only [Translate.Cfg.walkFrom]; exact walkRel_err' _ _ _
  | fuel + 1, level, base, t, H => by
    simp only [Translate.Cfg.walkFrom] at H ⊢
    by_cases hoa : c.oaOutOfRange (c.descAddr level base va) = true
    · simp only [hoa, ↓reduceIte]; exact walkRel_err' _ _ _
    · simp only [hoa, Bool.false_eq_true, ↓reduceIte] at H ⊢
      have hR := H _ List.mem_cons_self
      have Ht := fun y hy => H y (List.mem_cons_of_mem _ hy)
      clear H; revert hR Ht
      generalize readDesc m c.ee (c.descAddr level base va) = d0
      generalize readDesc m' c.ee (c.descAddr level base va) = d1
      intro hR Ht
      have key : (!d1.toNat.testBit 10 && !c.ha) = (!d0.toNat.testBit 10 && !c.ha) := by
        cases hha : c.ha
        · rw [hR.2.2.1 hha]
        · simp
      simp only [hR.1 0 (by omega) (by omega), hR.1 1 (by omega) (by omega),
        hR.1 16 (by omega) (by omega),
        fo_nextTable hR.1, fo_add hR.1, fo_contiguous hR.1, fo_outputAddr hR.1, key]
      refine walkRel_cons' _ ?_
      by_cases e1 : (!d0.toNat.testBit 0) = true
      · simp only [e1, ↓reduceIte]; exact walkRel_err' _ _ _
      · simp only [e1, Bool.false_eq_true, ↓reduceIte] at Ht ⊢
        by_cases e2 : (d0.toNat.testBit 1 && level != 3) = true
        · simp only [e2, ↓reduceIte] at Ht ⊢
          exact walkFrom_flags' c m m' va fuel _ _ _ Ht
        · simp only [e2, Bool.false_eq_true, ↓reduceIte] at Ht ⊢
          by_cases e3 : (d0.toNat.testBit 1 || c.blockOK level) = true
          · simp only [e3, ↓reduceIte]
            split
            · rename_i h4; (try simp only [h4, ↓reduceIte]); exact walkRel_err' _ _ _
            · rename_i h4; (try simp only [h4, Bool.false_eq_true, ↓reduceIte])
              split
              · rename_i h5; (try simp only [h5, ↓reduceIte]); exact walkRel_err' _ _ _
              · rename_i h5; (try simp only [h5, Bool.false_eq_true, ↓reduceIte])
                split
                · rename_i h6; (try simp only [h6, ↓reduceIte]); exact walkRel_err' _ _ _
                · rename_i h6; (try simp only [h6, Bool.false_eq_true, ↓reduceIte])
                  split
                  · rename_i h7; (try simp only [h7, ↓reduceIte]); exact walkRel_err' _ _ _
                  · rename_i h7; (try simp only [h7, Bool.false_eq_true, ↓reduceIte])
                    exact ⟨rfl, .inr ⟨_, _, _, _, _, rfl, rfl, hR⟩⟩
          · simp only [e3, Bool.false_eq_true, ↓reduceIte]; exact walkRel_err' _ _ _

/-- The memory attributes do not read the AF / dirty flags. -/
private theorem attrs_flags {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d')
    (acc : Access) : c.attrs acc d'.toNat = c.attrs acc d.toNat :=
  fo_attrs h acc


/-- **EL0 permissions under a descriptor step.** `DescStep` changes only AF (bit 10) and AP[2]
(bit 7), and AP[2] only on a `dbmWritable` leaf, whose effective AP[2] `el0Perms` already clears
(`AArch64_S1ApplyOutputPerms`): the EL0 read/write/execute permissions are unchanged. -/
theorem perms_step {c : Translate.Cfg} {d d' : BitVec 64} (h : Cycle.DescStep c d d')
    (t : TablePerms) : c.el0Perms t d'.toNat = c.el0Perms t d.toNat := by
  have h51 : d'.toNat.testBit 51 = d.toNat.testBit 51 := h.1 51 (by decide) (by decide)
  have h54 : d'.toNat.testBit 54 = d.toNat.testBit 54 := h.1 54 (by decide) (by decide)
  have h6 : d'.toNat.testBit 6 = d.toNat.testBit 6 := h.1 6 (by decide) (by decide)
  have hdb : c.dbmWritable d'.toNat = c.dbmWritable d.toNat := by
    unfold Translate.Cfg.dbmWritable; rw [h51]
  have hap : (if c.dbmWritable d'.toNat then field d'.toNat 7 6 &&& 1 else field d'.toNat 7 6) =
      (if c.dbmWritable d.toNat then field d.toNat 7 6 &&& 1 else field d.toNat 7 6) := by
    rw [hdb]
    cases hw : c.dbmWritable d.toNat
    · have h7 : d'.toNat.testBit 7 = d.toNat.testBit 7 := by
        rcases h.2.2.2 with h' | h'
        · rw [hw] at h'; cases h'
        · exact h'
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact field_congr_bits' fun k hk1 hk2 => by
        rcases (by omega : k = 6 ∨ k = 7) with rfl | rfl
        · exact h6
        · exact h7
    · simp only [↓reduceIte]
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      rcases k with _ | k
      · simp [h6]
      · simp [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0))]
  unfold Translate.Cfg.el0Perms
  simp only [hap, h54]

/-- An aligned read or fetch still translates after descriptor flag changes.
Only the success predicate is preserved. -/
theorem aligned_ok_step [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    (fetch : Bool) (c : Translate.Cfg) (m m' : PhysMem) (va : BitVec 64)
    (H : ∀ y ∈ (translate c m ⟨fetch, !fetch, false, true⟩ va).reads,
      Cycle.DescStep c (readDesc m c.ee y) (readDesc m' c.ee y))
    (h : (okResult (translate c m ⟨fetch, !fetch, false, true⟩ va)).isSome) :
    (okResult (translate c m' ⟨fetch, !fetch, false, true⟩ va)).isSome := by
  rcases hPW.translate_cases c m ⟨fetch, !fetch, false, true⟩ va with hc | ⟨hc, r, k, l, hw⟩ |
      ⟨hc, r, level, a, d, t, hw⟩
  · rw [hPW.translate_noleaf c m _ va hc] at h; simp [okResult] at h
  · rw [hPW.translate_walkErr c m _ va hc hw] at h; simp [okResult] at h
  · have hrel := walkFrom_flags' c m m' va 4 _ _ _
      (by rw [hPW.translate_reads c m _ va hc] at H; exact H)
    rw [hw] at hrel
    obtain ⟨hr, (⟨e, he, -⟩ | ⟨l', a', d', d'', t', ho, ho', hD⟩)⟩ := hrel
    · cases he
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
      have hw' : c.walkFrom m' va 4 c.startLevel c.tableBase0 {} =
          (r, .ok (level, a, d'', t)) := Prod.ext hr ho'
      obtain ⟨al, pf, idv, afw, dbw, hal, hpf, hidv, -, -, he⟩ :=
        hPW.translate_ok_shape c m _ va hc hw
      obtain ⟨al', pf', idv', afw', dbw', hal', hpf', hidv', -, -, he'⟩ :=
        hPW.translate_ok_shape c m' _ va hc hw'
      have hp := perms_step hD t
      have hat := attrs_flags (c := c) hD.1 ⟨fetch, !fetch, false, true⟩
      have a0 : al = false := by rw [hal]; simp
      have a0' : al' = false := by rw [hal']; simp
      have e2 : pf' = pf := by rw [hpf, hpf', hp]
      have e3 : idv' = idv := by rw [hidv, hidv', hp, hat]
      rw [he] at h
      rw [he', e2, e3, a0']
      rw [a0] at h
      cases idv <;> cases pf <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      all_goals first
        | (simp [okResult, okAltOf]; done)
        | (cases afw <;> simp (config := { decide := true }) [okResult, fAlts] at h <;> done)

/-- **The EL0 fetch stays successful under descriptor steps.** If every descriptor the EL0 fetch
walk of `va` reads changes only by a `DescStep`, a successful fetch translation stays successful:
the walk reaches the same leaf (`walkFrom_flags'`) with a flag-related descriptor, and the
alignment, permission and Device checks read neither flag (`perms_step`, `attrs_flags`). -/
theorem fetch_ok_step [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    (c : Translate.Cfg) (m m' : PhysMem) (va : BitVec 64)
    (H : ∀ y ∈ (translate c m ⟨true, false, false, true⟩ va).reads,
      Cycle.DescStep c (readDesc m c.ee y) (readDesc m' c.ee y))
    (h : (okResult (translate c m ⟨true, false, false, true⟩ va)).isSome) :
    (okResult (translate c m' ⟨true, false, false, true⟩ va)).isSome :=
  aligned_ok_step true c m m' va H h

/-- A successful data translation stays successful under a taken update,
whether or not the leaf's access flag was already set. -/
theorem data_ok_of_taken [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s e : State} (ti : Cycle.TakenInv s e) {x : BitVec 64} {c : Translate.Cfg}
    (cfg : cfgAt s x = some c)
    (ok : (okResult (translate c (memOf s) ⟨false, true, false, true⟩ x)).isSome) :
    (okResult (translate c (memOf e) ⟨false, true, false, true⟩ x)).isSome :=
  aligned_ok_step false c _ _ x (ti.2.2.1 x c _ cfg) ok

/-- **An EL0-fetchable address stays fetchable** along `TakenInv` with the configuration kept. -/
theorem fetchPA_of_taken [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s e : State} (ti : Cycle.TakenInv s e) (hc : ∀ x, cfgAt e x = cfgAt s x) {x : BitVec 64}
    (h : (el0FetchPA? s x).isSome) : (el0FetchPA? e x).isSome := by
  rcases hcs : cfgAt s x with _ | c
  · simp [el0FetchPA?, hcs] at h
  have hce : cfgAt e x = some c := (hc x).trans hcs
  have key := fetch_ok_step c (memOf s) (memOf e) x (fun y hy => ti.2.2.1 x c _ hcs y hy)
  rcases h1 : okResult (translate c (memOf s) ⟨true, false, false, true⟩ x) with _ | ⟨p, u⟩
  · simp [el0FetchPA?, hcs, h1] at h
  obtain ⟨⟨p', u'⟩, h2⟩ := Option.isSome_iff_exists.mp (key (by rw [h1]; rfl))
  simp [el0FetchPA?, hce, h2]

/-- The walk reads of a translation along `TakenInv` (configuration at the old state). -/
theorem reads_of_taken [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s e : State} (ti : Cycle.TakenInv s e) {va : BitVec 64} {c : Translate.Cfg}
    (hcs : cfgAt s va = some c) (acc : Access) :
    (translate c (memOf e) acc va).reads = (translate c (memOf s) acc va).reads :=
  (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' ti hcs acc).1

section Cycle
open Sail.ConcurrencyInterfaceV1 ArmFull.Functions IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg IsaWitness.Std.Release
open IsaWitness.Std.Cycle.Proof.S3V2Surge CertiFFI.Card.Rules.Release.Export.S3Rebuild

/-- **The two flag-only hops of an in-scope user cycle** from a `Start`: the fetch (`seeReset s`
to `sX`) and execute + end (`sX` to `seeReset t`), each a `TakenInv` with the configuration
kept. -/
theorem cycle_taken {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) :
    ∃ sX : State, TakenInv (seeReset s) sX ∧ (∀ va, cfgAt sX va = cfgAt (seeReset s) va) ∧
      TakenInv sX (seeReset t) ∧ ∀ va, cfgAt (seeReset t) va = cfgAt (seeReset s) va := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  have hAg := next_agree B hav hcyc
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid hend _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have hFH := fetchHyp_of_s3 B.H
    obtain ⟨ti, hcf, -⟩ := IsaWitness.Std.SveV1.fetchTaken
      IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr hFH hreach
    have hW : ExecW sX sMid := by
      rcases hmid with h | ⟨h, hel⟩
      · exact (instrOk_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h).1
      · exact (instrTaken_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h hel).1
    exact ⟨sX, ti, hcf, takenInv_congr' hend.memPreserved hend.tagsPreserved hW.2.2.2.2.2,
      fun va => cfgAt_of_agree hAg va⟩

end Cycle

end CertiFFI.Card.Rules.Release.Export.SvebCycleTaken
