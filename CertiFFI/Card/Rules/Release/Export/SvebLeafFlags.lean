module

public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrame

/-!
# The translation leaf under flag-only descriptor steps (card v2, `NormalLeaf` transport)

`leaf_flags`: when every descriptor a walk reads changes only by a `DescStep` (the AF / dirty
flags), the walk in the new memory has a leaf only where the old one did, at the same level and
address, with a flag-only related descriptor. The walk relation is S3V2.TakenInv's (its private
lemmas are restated here; that file is unchanged). `attrs_flags`: the memory attributes (AttrIndx,
SH) do not read the flags.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.SvebLeafFlags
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

/-- **The leaf under flag-only descriptor steps.** -/
private theorem leaf_flags [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    (c : Translate.Cfg) (m m' : PhysMem) (acc : Access) (va : BitVec 64)
    (H : ∀ y ∈ (translate c m acc va).reads,
      Cycle.DescStep c (readDesc m c.ee y) (readDesc m' c.ee y)) :
    ∀ l a d' t, (translate c m' acc va).leaf = some (l, a, d', t) →
      ∃ d, (translate c m acc va).leaf = some (l, a, d, t) ∧ FlagsOnly d d' := by
  intro l0 a0 dd t0 hl
  rcases hPW.translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · rw [hPW.translate_noleaf c m' acc va hc] at hl; cases hl
  · have hrel := walkFrom_flags' c m m' va 4 _ _ _
      (by rw [hPW.translate_reads c m acc va hc] at H; exact H)
    rw [hw] at hrel
    obtain ⟨hr, (⟨e, he, he'⟩ | ⟨l', a', d', d'', t', ho, -, -⟩)⟩ := hrel
    · simp only [Except.error.injEq] at he; subst he
      have hw' : c.walkFrom m' va 4 c.startLevel c.tableBase0 {} = (r, .error (k, l)) :=
        Prod.ext hr he'
      rw [hPW.translate_walkErr c m' acc va hc hw'] at hl; cases hl
    · cases ho
  · have hrel := walkFrom_flags' c m m' va 4 _ _ _
      (by rw [hPW.translate_reads c m acc va hc] at H; exact H)
    rw [hw] at hrel
    obtain ⟨hr, (⟨e, he, -⟩ | ⟨l', a', d', d'', t', ho, ho', hD⟩)⟩ := hrel
    · cases he
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
      have hw' : c.walkFrom m' va 4 c.startLevel c.tableBase0 {} =
          (r, .ok (level, a, d'', t)) := Prod.ext hr ho'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, he⟩ := hPW.translate_ok_shape c m acc va hc hw
      obtain ⟨_, _, _, _, _, _, _, _, _, _, he'⟩ := hPW.translate_ok_shape c m' acc va hc hw'
      rw [he'] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
      exact ⟨d, by rw [he], hD.1⟩


open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open CertiFFI.Card.Rules.Release.Export.ReadReadyView in
/-- **`NormalLeaf` is kept by a taken fetch step**: the walk descriptors change only by
`DescStep` and the configuration is the same, so the Normal (non-Device) leaf of a data read
stays Normal. -/
theorem normalLeaf_of_taken [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s e : State} (ti : Cycle.TakenInv s e) (hc : ∀ x, cfgAt e x = cfgAt s x) {x : BitVec 64}
    (hn : NormalLeaf s x) : NormalLeaf e x := by
  intro c hce level a d t hl
  have hcs : cfgAt s x = some c := (hc x).symm.trans hce
  obtain ⟨d0, hl0, hF⟩ := leaf_flags c (memOf s) (memOf e) _ x
    (fun y hy => ti.2.2.1 x c _ hcs y hy) level a d t hl
  rw [attrs_flags hF]
  exact hn c hcs level a d0 t hl0

open CertiFFI.Card.Rules.Release.Export.ReadReadyView in
/-- **`NormalLeaf` at an instruction's case-program start state** (`SEE` set at the executing
state, same memory), from `NormalLeaf` at the cycle start. -/
theorem normalLeaf_site [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 st : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (hr : st.regs = Register.SEE.set see s0.regs) (hm : st.mem = s0.mem) {x : BitVec 64}
    (hn : NormalLeaf s x) : NormalLeaf st x := by
  obtain ⟨ti, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
  have hn0 := normalLeaf_of_taken ti cfg hn
  have cst : ∀ x, cfgAt st x = cfgAt s0 x := fun x =>
    (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
      { s0 with regs := Register.SEE.set see s0.regs } st x hr).trans
      (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 see x)
  have hmo : memOf st = memOf s0 := by unfold memOf; rw [hm]
  intro c' hc' level a d t hl
  rw [hmo] at hl
  exact hn0 c' ((cst x).symm.trans hc') level a d t hl

end CertiFFI.Card.Rules.Release.Export.SvebLeafFlags
