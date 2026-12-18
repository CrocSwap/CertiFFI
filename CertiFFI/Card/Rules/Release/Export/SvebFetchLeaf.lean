/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.Export.SvebCycleTaken

/-!
# `Release.Export.SvebFetchLeaf`: the EL0 fetch leaf under descriptor steps (D2376 3c-1, sve-b)

`fetch_leaf_step`: if every descriptor the EL0 fetch walk of `va` reads changes only by a
`DescStep`, a translation with no residual keeps none, and a later successful translation was
already successful at the same output address (the backward direction: no fault-to-ok flip).
`fetchLeaf_of_taken`: its state form along `TakenInv`, carrying "the fetch bytes are non-MMIO
and present" forward.

A separate module, not `SvebCycleTaken`, so that `SvebCycleTaken` (imported by `W1Seal` and other
near-limit modules) is unchanged (rwcheck C4). The walk-relation helpers are `SvebCycleTaken`'s
private ones, restated privately here, as that file restates `SvebLeafFlags`'s.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebCycleTaken
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebCycleTaken (perms_step)
namespace CertiFFI.Card.Rules.Release.Export.SvebFetchLeaf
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

/-- **The EL0 fetch's residuals and successful PA under descriptor steps** (D2376 3c-1, the
companion of `fetch_ok_step`). If every descriptor the EL0 fetch walk of `va` reads changes only by
a `DescStep`, a translation with no residual keeps none (the Device and permission checks read no
flag, and AF is only ever set, so an AF update on a fault cannot appear), and a later successful
translation was already successful, at the same output address (the leaf's address fields are not
flags). -/
theorem fetch_leaf_step [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    (c : Translate.Cfg) (m m' : PhysMem) (va : BitVec 64)
    (H : ∀ y ∈ (translate c m ⟨true, false, false, true⟩ va).reads,
      Cycle.DescStep c (readDesc m c.ee y) (readDesc m' c.ee y))
    (hres : (translate c m ⟨true, false, false, true⟩ va).residuals = []) :
    (translate c m' ⟨true, false, false, true⟩ va).residuals = [] ∧
      ∀ pa up', okResult (translate c m' ⟨true, false, false, true⟩ va) = some (pa, up') →
        ∃ up, okResult (translate c m ⟨true, false, false, true⟩ va) = some (pa, up) := by
  rcases hPW.translate_cases c m ⟨true, false, false, true⟩ va with hc | ⟨hc, r, k, l, hw⟩ |
      ⟨hc, r, level, a, d, t, hw⟩
  · rw [hPW.translate_noleaf c m' _ va hc]
    exact ⟨rfl, fun pa up' h => by simp [okResult] at h⟩
  · have hrel := walkFrom_flags' c m m' va 4 _ _ _
      (by rw [hPW.translate_reads c m _ va hc] at H; exact H)
    rw [hw] at hrel
    obtain ⟨hr, (⟨e, he, he'⟩ | ⟨_, _, _, _, _, ho, -, -⟩)⟩ := hrel
    · cases he
      have hw' : c.walkFrom m' va 4 c.startLevel c.tableBase0 {} = (r, .error (k, l)) :=
        Prod.ext hr he'
      rw [hPW.translate_walkErr c m' _ va hc hw']
      exact ⟨rfl, fun pa up' h => by simp [okResult] at h⟩
    · cases ho
  · have hrel := walkFrom_flags' c m m' va 4 _ _ _
      (by rw [hPW.translate_reads c m _ va hc] at H; exact H)
    rw [hw] at hrel
    obtain ⟨hr, (⟨e, he, -⟩ | ⟨l', a', d', d'', t', ho, ho', hD⟩)⟩ := hrel
    · cases he
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
      have hw' : c.walkFrom m' va 4 c.startLevel c.tableBase0 {} =
          (r, .ok (level, a, d'', t)) := Prod.ext hr ho'
      obtain ⟨al, pf, idv, afw, dbw, hal, hpf, hidv, hafw, -, he⟩ :=
        hPW.translate_ok_shape c m _ va hc hw
      obtain ⟨al', pf', idv', afw', dbw', hal', hpf', hidv', hafw', -, he'⟩ :=
        hPW.translate_ok_shape c m' _ va hc hw'
      have hp := perms_step hD t
      have hat := attrs_flags (c := c) hD.1 ⟨true, false, false, true⟩
      have a0 : al = false := by rw [hal]; rfl
      have a0' : al' = false := by rw [hal']; rfl
      have e2 : pf' = pf := by rw [hpf, hpf', hp]
      have e3 : idv' = idv := by rw [hidv, hidv', hp, hat]
      have eo : c.outputAddr level (c.leafBase level d''.toNat) d''.toNat va =
          c.outputAddr level (c.leafBase level d.toNat) d.toNat va := fo_outputAddr hD.1 level va
      have haf : afw' = true → afw = true := by
        rw [hafw, hafw']
        intro h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
        refine ⟨h.1, ?_⟩
        cases hb : d.toNat.testBit 10
        · rfl
        · have := hD.2.1 hb
          rw [h.2] at this
          cases this
      have he0 := he
      rw [he] at hres
      rw [he', e2, e3, a0']
      rw [a0] at hres
      clear hp hat hpf hpf' hidv hidv' hal hal' he hw hw' ho' hr H hafw hafw'
      constructor
      · cases idv <;> cases pf <;> cases afw' <;> cases afw <;>
          simp only [Bool.false_or, Bool.or_false, Bool.true_or, Bool.and_true, Bool.and_false,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            List.nil_append, List.cons_append, reduceCtorEq] at hres haf ⊢
        all_goals first
          | rfl
          | exact absurd (haf rfl) Bool.false_ne_true
          | exact (haf trivial).elim
          | exact absurd hres (by simp)
      · intro pa up' h
        rw [he0, a0]
        cases idv <;> cases pf <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        · simp only [okResult, okAltOf, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, -⟩ := h
          exact ⟨_, eo.symm, rfl⟩
        · cases afw' <;> simp [okResult, fAlts] at h
        · cases afw' <;> simp [okResult, fAlts] at h
        · cases afw' <;> simp [okResult, fAlts] at h

/-- **The code leaf facts along `TakenInv`** (D2376 3c-1), with the configuration kept: if the EL0
fetch translation of `x` has no residual and, when it succeeds, reaches 4 present, non-MMIO bytes,
both stay so (`fetch_leaf_step`; the bytes stay present, `TakenInv`'s last clause). -/
theorem fetchLeaf_of_taken [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s e : State} (ti : Cycle.TakenInv s e) {x : BitVec 64} {c : Translate.Cfg}
    (hcs : cfgAt s x = some c)
    (hres : (translate c (memOf s) ⟨true, false, false, true⟩ x).residuals = [])
    (hbk : ∀ pa up, okResult (translate c (memOf s) ⟨true, false, false, true⟩ x) = some (pa, up) →
      ∀ i < 4, isMMIO (pa + i) = false ∧ (s.mem.get? (pa + i)).isSome) :
    (translate c (memOf e) ⟨true, false, false, true⟩ x).residuals = [] ∧
      ∀ pa up, okResult (translate c (memOf e) ⟨true, false, false, true⟩ x) = some (pa, up) →
        ∀ i < 4, isMMIO (pa + i) = false ∧ (e.mem.get? (pa + i)).isSome := by
  obtain ⟨r, hok⟩ := fetch_leaf_step c (memOf s) (memOf e) x
    (fun y hy => ti.2.2.1 x c _ hcs y hy) hres
  refine ⟨r, fun pa up h i hi => ?_⟩
  obtain ⟨up0, h0⟩ := hok pa up h
  obtain ⟨m1, m2⟩ := hbk pa up0 h0 i hi
  exact ⟨m1, ti.2.2.2 _ m2⟩

end CertiFFI.Card.Rules.Release.Export.SvebFetchLeaf
