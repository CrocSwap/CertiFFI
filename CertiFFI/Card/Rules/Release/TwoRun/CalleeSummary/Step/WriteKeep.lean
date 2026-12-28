/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebCycleTaken
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
/-!
# `Release.TwoRun.CalleeSummary.Step.WriteKeep`: EL0 writability across a hop (D2309 C1)

The write twin of `SvebCycleTaken.fetch_ok_step` / `fetchPA_of_taken`: under descriptor steps (AF;
AP[2] only on a `dbmWritable` leaf) a successful EL0 write translation stays successful, so an
EL0-writable VA stays EL0-writable along `TakenInv` with the configuration kept (`Hop.writable`).
The store sites' `el0Write?` premise (`WriteReadyViewAF.store_writeReady_af`) is carried along a
callee's trace this way. The walk relation lemmas are `SvebCycleTaken`'s private ones, restated
privately here (that file is unchanged).
-/
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.WriteKeep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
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

/-- **The EL0 write stays successful under descriptor steps** (`fetch_ok_step` for the write
access): the walk reaches the same leaf with a flag-related descriptor, and the permission check
reads neither flag (`SvebCycleTaken.perms_step`). -/
theorem write_ok_step [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    (c : Translate.Cfg) (m m' : PhysMem) (va : BitVec 64)
    (H : ∀ y ∈ (translate c m ⟨false, false, true, true⟩ va).reads,
      Cycle.DescStep c (readDesc m c.ee y) (readDesc m' c.ee y))
    (h : (okResult (translate c m ⟨false, false, true, true⟩ va)).isSome) :
    (okResult (translate c m' ⟨false, false, true, true⟩ va)).isSome := by
  rcases hPW.translate_cases c m ⟨false, false, true, true⟩ va with hc | ⟨hc, r, k, l, hw⟩ |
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
      have hp := IsaWitness.Release.Export.SvebCycleTaken.perms_step hD t
      have a0 : al = false := by rw [hal]; simp
      have a0' : al' = false := by rw [hal']; simp
      have i0 : idv = false := by rw [hidv]; rfl
      have i0' : idv' = false := by rw [hidv']; rfl
      have e2 : pf' = pf := by rw [hpf, hpf', hp]
      rw [he] at h
      rw [he', e2, a0', i0']
      rw [a0, i0] at h
      cases pf <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      all_goals first
        | (simp [okResult, okAltOf]; done)
        | (cases afw <;> simp (config := { decide := true }) [okResult, fAlts] at h <;> done)

/-- **An EL0-writable address stays writable** along `TakenInv` with the configuration kept. -/
theorem write_of_taken [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s e : State} (ti : Cycle.TakenInv s e) (hc : ∀ x, cfgAt e x = cfgAt s x) {x : BitVec 64}
    (h : (Translate.el0Write? s x).isSome) : (Translate.el0Write? e x).isSome := by
  rcases hcs : cfgAt s x with _ | c
  · simp [Translate.el0Write?, hcs] at h
  have hce : cfgAt e x = some c := (hc x).trans hcs
  have key := write_ok_step c (memOf s) (memOf e) x (fun y hy => ti.2.2.1 x c _ hcs y hy)
  simp only [Translate.el0Write?, hcs, Option.bind_eq_bind, Option.bind_some] at h
  simp only [Translate.el0Write?, hce, Option.bind_eq_bind, Option.bind_some]
  exact key h

/-- **Writability along a hop.** -/
theorem _root_.CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Hop.writable
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s e : State} (h : Step.Hop s e) {x : BitVec 64}
    (hx : (Translate.el0Write? s x).isSome) : (Translate.el0Write? e x).isSome :=
  write_of_taken h.1 h.2 hx

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.WriteKeep
