/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29bDefs

public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29a

/-!
# `Release.Export.D2049.SvebKit29b`: the non-reflexive run for `fetchLeaf_of_taken` (D2376 3c-1)

The second half of `SvebKit29` (split for rwcheck C4). `sC` is `IscSealWitness.stS` with its
fetch leaf's AF bit cleared in memory; the run `sC → stS` is the hardware AF update of that leaf,
a `TakenInv`, and the D2049 joint witness of `SvebFetchLeaf.fetchLeaf_of_taken` is at it.
-/

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29b
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness (stS)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6 (fa c0 c0_eq descStep_refl)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29 (leafA mClr ha0 clr_res clr_leaf)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29a (leafA_eq ee0)

/-- Setting AF is a `DescStep` when hardware AF is on (`SvebKit29`'s private lemma, restated). -/
private theorem descStep_setAF (c : Cfg) (d : BitVec 64) (hha : c.ha = true) :
    DescStep c d (d ||| (1#64 <<< 10)) := by
  have e : (1#64 <<< 10).toNat = 2 ^ 10 := by decide
  have tb : ∀ k,
      (d ||| (1#64 <<< 10)).toNat.testBit k = (d.toNat.testBit k || decide (10 = k)) := by
    intro k
    rw [BitVec.toNat_or, Nat.testBit_or, e, Nat.testBit_two_pow]
  refine ⟨fun k h7 h10 => ?_, fun _ => ?_, fun h => ?_, .inr ?_⟩
  · rw [tb]; simp [Ne.symm h10]
  · rw [tb]; simp
  · rw [hha] at h; cases h
  · rw [tb]; simp

/-! ### A non-reflexive run (reviewer-2 MED-1 part 2)

`sC` is `stS` with the fetch leaf's AF bit cleared in memory (one byte, `leafA + 1`). The run
`sC → stS` is the hardware AF update of that leaf: `TakenInv sC stS` holds with the one changed
byte inside a descriptor the fetch walk reads, every descriptor read of every translation at `sC`
changing only by a `DescStep` (the leaf by `descStep_setAF`, under both halves' configurations,
which have hardware AF on and little-endian descriptors; every other descriptor unchanged, since
descriptor addresses are 8-aligned), and memory presence kept. -/

set_option maxRecDepth 20000 in
private theorem up_cfg :
    (cfgAt stS 0xFFFF000000000000#64).any (fun c => c.ha && c.ee == false) = true := by
  decide +kernel

private theorem clr_pa : (okResult (translate c0 mClr fa 0#64)).all
    (fun x => decide (x.1 + 4 ≤ 0x4000 ∨ (0x20000 ≤ x.1 ∧ x.1 + 4 ≤ 0x21000))) = true := by
  decide +kernel

private theorem clr_mem : leafA ∈ (translate c0 mClr fa 0#64).reads := by decide +kernel

private theorem sC_mem : sC.mem = memSC := rfl

theorem get_sC (a : Nat) :
    sC.mem.get? a = if a = 0x3001 then some vC else stS.mem.get? a := by
  rw [sC_mem, memSC, _root_.Std.ExtHashMap.get?_eq_getElem?,
    _root_.Std.ExtHashMap.getElem?_insert, _root_.Std.ExtHashMap.get?_eq_getElem?]
  by_cases h : a = 0x3001
  · rw [if_pos (by rw [h]; rfl), if_pos h]
  · rw [if_neg (by simp only [beq_iff_eq]; omega), if_neg h]

theorem memC : memOf sC = mClr := by
  funext x
  have e := congrFun CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.mem x
  change sC.mem.getD x 0 = _
  change stS.mem.getD x 0 = _ at e
  rw [_root_.Std.ExtHashMap.getD_eq_getD_getElem?, ← _root_.Std.ExtHashMap.get?_eq_getElem?,
    get_sC]
  rw [_root_.Std.ExtHashMap.getD_eq_getD_getElem?, ← _root_.Std.ExtHashMap.get?_eq_getElem?] at e
  unfold mClr
  by_cases h : x = 0x3001
  · rw [if_pos h, if_pos h, Option.getD_some, vC, h]
  · rw [if_neg h, if_neg h, e]

theorem cfg_sC (va : BitVec 64) : cfgAt sC va = cfgAt stS va :=
  IsaWitness.Release.TwoRun.cfgAt_with_mem stS _ va

private theorem cfg_any {va : BitVec 64} {c : Cfg} (h : cfgAt sC va = some c) :
    c.ha = true ∧ c.ee = false := by
  rw [cfg_sC] at h
  by_cases hb : va.getLsbD 55 = true
  · rw [IsaWitness.Std.UserView.cfgAt_sameVARange stS va 0xFFFF000000000000#64
      (by rw [hb]; decide +kernel)] at h
    have u := up_cfg
    rw [h] at u
    simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at u
    exact u
  · rw [IsaWitness.Std.UserView.cfgAt_sameVARange stS va 0#64
      (by simp only [Bool.not_eq_true] at hb; rw [hb]; decide +kernel), c0_eq] at h
    obtain rfl := Option.some.inj h
    exact ⟨ha0, ee0⟩

private theorem walkFrom_reads_aligned8' [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    (c : Translate.Cfg) (m : Translate.PhysMem) (va : BitVec 64) :
    ∀ fuel level base perms, base % 8 = 0 →
      ∀ d ∈ (c.walkFrom m va fuel level base perms).1, d % 8 = 0 := by
  intro fuel
  induction fuel with
  | zero => intro level base perms _ d hd; simp [Translate.Cfg.walkFrom] at hd
  | succ f ih =>
    intro level base perms hbase d hd
    unfold Translate.Cfg.walkFrom at hd
    dsimp only at hd
    split at hd
    · simp at hd
    · simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hAS.descAddr_aligned c level base va hbase
      · split at hd
        · simp at hd
        · split at hd
          · exact ih _ _ _ (hAS.nextTable_aligned c _) d hd
          · split at hd
            · repeat' (split at hd <;> try simp at hd)
              all_goals simp at hd
            · simp at hd

private theorem reads_aligned8 (c : Translate.Cfg) (m : Translate.PhysMem) (acc : Translate.Access)
    (va : BitVec 64) : ∀ d ∈ (translate c m acc va).reads, d % 8 = 0 := by
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · unfold translate; simp [hc]
  · rw [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_reads
      c m acc va hc]
    exact walkFrom_reads_aligned8' c m va 4 _ _ _
      (IsaWitness.ModelIface.Arch.S3Straddle.Facts.tableBase0_aligned
        (hMF := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch) c)

private theorem readDesc_congr (m m' : PhysMem) (ee : Bool) (a : Nat)
    (h : ∀ i < 8, m (a + i) = m' (a + i)) : readDesc m ee a = readDesc m' ee a := by
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem tk_mem (a : Nat) (ha : stS.mem.get? a ≠ sC.mem.get? a) :
    OkWritePage sC a ∨ ∃ (va : BitVec 64) (c : Cfg) (acc : Access), cfgAt sC va = some c ∧
      ∃ d ∈ (translate c (memOf sC) acc va).reads, d ≤ a ∧ a < d + 8 := by
  by_cases h : a = 0x3001
  · refine .inr ⟨0#64, c0, fa, (cfg_sC _).trans c0_eq, leafA, ?_, ?_, ?_⟩
    · rw [memC]; exact clr_mem
    · rw [leafA_eq, h]; decide
    · rw [leafA_eq, h]; decide
  · exact (ha (by rw [get_sC, if_neg h])).elim

private theorem tk_desc (va : BitVec 64) (c : Cfg) (acc : Access) (hc : cfgAt sC va = some c)
    (d : Nat) (hd : d ∈ (translate c (memOf sC) acc va).reads) :
    DescStep c (readDesc (memOf sC) c.ee d) (readDesc (memOf stS) c.ee d) := by
  have h8 := reads_aligned8 c _ acc va d hd
  obtain ⟨hha, hee⟩ := cfg_any hc
  rw [memC, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.mem, hee]
  by_cases hdl : d = 0x3000
  · have cl := clr_leaf
    rw [ee0, leafA_eq] at cl
    rw [hdl, cl]
    exact descStep_setAF c _ hha
  · rw [readDesc_congr mClr CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.byteC false d
      (fun i hi => by unfold mClr; rw [if_neg (by omega)])]
    exact descStep_refl _ _

private theorem tk_pres (a : Nat) (ha : (sC.mem.get? a).isSome) : (stS.mem.get? a).isSome := by
  by_cases h : a = 0x3001
  · rw [h]
    exact (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.backed 0x3001 (.inl (by decide))).1
  · rw [get_sC, if_neg h] at ha; exact ha

/-- The run `sC → stS` (the hardware AF update of the fetch leaf) is a `TakenInv`. -/
theorem takenC : TakenInv sC stS := ⟨rfl, tk_mem, tk_desc, tk_pres⟩

private theorem hbkC : ∀ pa up, okResult (translate c0 (memOf sC) fa 0#64) = some (pa, up) →
      ∀ i < 4, isMMIO (pa + i) = false ∧ (sC.mem.get? (pa + i)).isSome := by
  intro pa up h i hi
  rw [memC] at h
  have hp := clr_pa
  rw [h] at hp
  simp only [Option.all_some, decide_eq_true_eq] at hp
  obtain ⟨b1, b2⟩ := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.backed (pa + i) (by omega)
  refine ⟨b2, ?_⟩
  rw [get_sC]
  by_cases hx : pa + i = 0x3001
  · rw [if_pos hx]; rfl
  · rw [if_neg hx]; exact b1

/-- D2049 joint witness of: SvebFetchLeaf.fetchLeaf_of_taken (the non-reflexive run
`sC → stS`: the hardware AF update of the fetch leaf; the fetch at `sC`, VA `0`, succeeds with no
residual at a PA in RAM). -/
theorem w_fetchLeaf_of_taken : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    ∃ s e : State, TakenInv s e ∧ ∃ (x : BitVec 64) (c : Cfg), cfgAt s x = some c ∧
      (translate c (memOf s) ⟨true, false, false, true⟩ x).residuals = [] ∧
      ∀ pa up, okResult (translate c (memOf s) ⟨true, false, false, true⟩ x) = some (pa, up) →
        ∀ i < 4, isMMIO (pa + i) = false ∧ (s.mem.get? (pa + i)).isSome :=
  ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk,
    sC, stS, takenC, 0#64, c0, (cfg_sC _).trans c0_eq, by rw [memC]; exact clr_res, hbkC⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29b
