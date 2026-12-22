/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair
public import CertiFFI.Card.Tests.TwoRun.CycleFetchWitness
import IsaWitness.ModelIface.Step.Export.UserZScope
import IsaWitness.ModelIface.Arch.Export.UserFetchRegs

/-!
# `Release.TwoRun.CycleFetchPairWitness`: non-vacuity witness for `sFetchPairAt_cyclePubE`

Closes Reviewer-2 MED-1 on `sFetchPairAt_cyclePubE` (`CycleFetchPair`): exhibits a concrete label
`w11FetchLab` (`pub := cyclePubE`, `pubMem := fun _ => True`, `inv := fun _ => True`, `sinv` =
the `W11.st` orbit varying the secret vector bank `_Z`) satisfying **all five** hypotheses of
`sFetchPairAt_cyclePubE` (`hS`, `huregs`, `hfetch`, `hinvF`, `hsinvF`), together with:
* `w11FetchLab_distinct`: two genuinely distinct states `s₁, s₂` (`s₁.regs ≠ s₂.regs`, differing
  in secret `_Z[0]`, not in `cyclePubE`) with `SLow w11FetchLab s₁ s₂`.
* `sFetchPairAt_w11_discharged`: `SFetchPairAt eraseValue w11FetchLab w11FetchLab w11FetchLab
  (fun _ => True)` proved directly by instantiating `sFetchPairAt_cyclePubE`.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak CertiFFI.Grades
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Tests.State.W11 (st)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384

/-- Orbit of `W11.st` varying only the secret SVE vector bank `_Z` (preserving `mem` and
`choiceState`, allowing arbitrary `events` and `choiceOcc`). -/
@[expose] noncomputable def w11FetchSinv (s : State) : Prop :=
  s.mem = st.mem ∧ s.choiceState = st.choiceState ∧
  ∃ z : Vector (BitVec 2048) 32, s.regs = { st.regs with _Z := z }

/-- Concrete cycle fetch label at the `W11.st` `_Z`-orbit with `pub = cyclePubE`. -/
@[expose] noncomputable def w11FetchLab : SLab :=
  { lab := w11Reg, sinv := w11FetchSinv }

private abbrev W11Checks : Prop :=
  st.regs.BTypeCompatible = false ∧
  Register.__InstructionStep.get st.regs = false ∧
  Register.InGuardedPage.get st.regs = false ∧
  st.regs.PSTATE.nRW = 0#1 ∧
  st.regs.PSTATE.IL = 0#1 ∧
  st.regs.PSTATE.EL = EL0 ∧
  _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get st.regs) = 0#1 ∧
  _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get st.regs) = 0#1 ∧
  _get_EDSCR_Type_HDE (Register._EDSCR.get st.regs) = 0#1 ∧
  Register.__tlb_enabled.get st.regs = false ∧
  featureAt st.regs .FEAT_RME = false ∧
  featureAt st.regs .FEAT_LSE2 = true ∧
  (match cfgAt st 0#64 with
   | some c =>
     (fetchInstrGp (translate c CertiFFI.Card.Tests.State.W11.byte fetchAccess 0#64) ==
       some false) &&
     ((translate c CertiFFI.Card.Tests.State.W11.byte fetchAccess 0#64).alts.length == 1)
   | none => false) = true

private theorem w11_checks : W11Checks := by decide +kernel

private theorem w11_btype : st.regs.BTypeCompatible = false := w11_checks.1
private theorem w11_step : Register.__InstructionStep.get st.regs = false := w11_checks.2.1
private theorem w11_igp : Register.InGuardedPage.get st.regs = false := w11_checks.2.2.1
private theorem w11_a64 : st.regs.PSTATE.nRW = 0#1 := w11_checks.2.2.2.1
private theorem w11_legal : st.regs.PSTATE.IL = 0#1 := w11_checks.2.2.2.2.1
private theorem w11_el0 : st.regs.PSTATE.EL = EL0 := w11_checks.2.2.2.2.2.1
private theorem w11_ssOff :
    _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get st.regs) = 0#1 := w11_checks.2.2.2.2.2.2.1
private theorem w11_mdeOff :
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get st.regs) = 0#1 := w11_checks.2.2.2.2.2.2.2.1
private theorem w11_hdeOff :
    _get_EDSCR_Type_HDE (Register._EDSCR.get st.regs) = 0#1 := w11_checks.2.2.2.2.2.2.2.2.1
private theorem w11_tlbOff :
    Register.__tlb_enabled.get st.regs = false := w11_checks.2.2.2.2.2.2.2.2.2.1
private theorem w11_rmeOff :
    featureAt st.regs .FEAT_RME = false := w11_checks.2.2.2.2.2.2.2.2.2.2.1
private theorem w11_lse2On :
    featureAt st.regs .FEAT_LSE2 = true := w11_checks.2.2.2.2.2.2.2.2.2.2.2.1

private theorem w11_gp_false :
    (match cfgAt st 0#64 with
    | some c =>
      fetchInstrGp (translate c CertiFFI.Card.Tests.State.W11.byte fetchAccess 0#64) == some false
    | none => false) = true := by
  have h := w11_checks.2.2.2.2.2.2.2.2.2.2.2.2
  cases hc : cfgAt st 0#64 with
  | none => rw [hc] at h; cases h
  | some c => rw [hc] at h; exact (Bool.and_eq_true_iff.mp h).1

private theorem w11_alts_len :
    (match cfgAt st 0#64 with
    | some c0 =>
      (translate c0 CertiFFI.Card.Tests.State.W11.byte fetchAccess 0#64).alts.length == 1
    | none => false) = true := by
  have h := w11_checks.2.2.2.2.2.2.2.2.2.2.2.2
  cases hc : cfgAt st 0#64 with
  | none => rw [hc] at h; cases h
  | some c => rw [hc] at h; exact (Bool.and_eq_true_iff.mp h).2

private theorem regmap_set_eq_self {κ α : Type} [DecidableEq κ] {m : RegMap κ α} {k : κ} {v : α}
    (h : m k = v) : m.set k v = m := by
  funext k'; simp only [RegMap.set]; split
  · rename_i heq; subst heq; exact h.symm
  · rfl

private theorem fetchInstrRegs_none_of_false (r : Regs)
    (hb0 : r.BTypeCompatible = false) (hs0 : r.bank_Bool .__InstructionStep = false) :
    fetchInstrRegs r none = r := by
  unfold fetchInstrRegs
  have hb : Register.BTypeCompatible.set false r = r := by
    cases r; simp [Register.BTypeCompatible] at hb0 ⊢; exact hb0
  rw [hb]
  show { r with bank_Bool := r.bank_Bool.set .__InstructionStep false } = r
  rw [regmap_set_eq_self hs0]

private theorem fetchInstrRegs_some_false_of_false (r : Regs)
    (hb0 : r.BTypeCompatible = false) (hs0 : r.bank_Bool .__InstructionStep = false)
    (hg0 : r.bank_Bool .InGuardedPage = false) :
    fetchInstrRegs r (some false) = r := by
  have h1 := fetchInstrRegs_none_of_false r hb0 hs0
  unfold fetchInstrRegs at h1 ⊢
  dsimp only at h1 ⊢
  rw [h1]
  show { r with bank_Bool := r.bank_Bool.set .InGuardedPage false } = r
  rw [regmap_set_eq_self hg0]

private theorem fetchInstrRegs_w11_none (z : Vector (BitVec 2048) 32) :
    fetchInstrRegs { st.regs with _Z := z } none = { st.regs with _Z := z } :=
  fetchInstrRegs_none_of_false { st.regs with _Z := z } w11_btype w11_step

private theorem fetchInstrRegs_w11_some_false (z : Vector (BitVec 2048) 32) :
    fetchInstrRegs { st.regs with _Z := z } (some false) = { st.regs with _Z := z } :=
  fetchInstrRegs_some_false_of_false { st.regs with _Z := z } w11_btype w11_step w11_igp

private theorem userContentRegsEq_Z (r : Regs) (z₁ z₂ : Vector (BitVec 2048) 32) :
    UserContentRegsEq { r with _Z := z₁ } { r with _Z := z₂ } := by
  unfold UserContentRegsEq userContentOf
  have hw : ∀ x : BitVec 64, withUserBits x x = x := fun x => by
    unfold withUserBits
    ext i
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
    cases x[i] <;> simp
  have hsel : ∀ (m : RegMap Bank_BitVec_64 (BitVec 64)) (k : Bank_BitVec_64),
      m.set k (m k) = m := fun m k => regmap_set_eq_self rfl
  simp only [Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
    Regs.ref_BitVec_64, hw, hsel]

private theorem agree_cyclePubE_Z (r : Regs) (z₁ z₂ : Vector (BitVec 2048) 32) :
    Agree cyclePubE { r with _Z := z₁ } { r with _Z := z₂ } := by
  have hno : cyclePubE.all (fun l =>
      match l with | .z _ | .vlow _ => false | _ => true) = true := by decide
  intro l hl
  have hm := List.all_eq_true.mp hno l hl
  have hcopy : ∀ (l : Loc), (match l with | .z _ | .vlow _ => false | _ => true) = true →
      l.copy { r with _Z := z₁ } { r with _Z := z₂ } = { r with _Z := z₂ } := by
    intro l' h'
    have eq := LocAlg.copy_self l' { r with _Z := z₂ }
    cases l' with
    | z _ => cases h'
    | vlow _ => cases h'
    | field f => cases f <;> exact eq
    | _ => exact eq
  exact hcopy l hm

private theorem z_ne_of_v (r : Regs) (v₀ v₁ : BitVec 2048) (hneq : v₀ ≠ v₁) :
    ({ r with _Z := Vector.replicate 32 v₀ } : Regs) ≠ { r with _Z := Vector.replicate 32 v₁ } := by
  intro h
  have hg := congrArg (fun q : Regs => q._Z[0]) h
  exact hneq (by simpa only [Vector.getElem_replicate] using hg)

private theorem w11FetchLab_low_Z (s : State) (hm : s.mem = st.mem)
    (hc : s.choiceState = st.choiceState) (z₁ z₂ : Vector (BitVec 2048) 32) :
    SLow w11FetchLab { s with regs := { st.regs with _Z := z₁ } }
      { s with regs := { st.regs with _Z := z₂ } } :=
  ⟨⟨agree_cyclePubE_Z st.regs z₁ z₂, rfl, rfl, fun _ _ => rfl, trivial, trivial⟩,
   ⟨hm, hc, z₁, rfl⟩, ⟨hm, hc, z₂, rfl⟩⟩

theorem w11FetchLab_distinct :
    ∃ s₁ s₂ : State, s₁.regs ≠ s₂.regs ∧ SLow w11FetchLab s₁ s₂ := by
  let v₀ : BitVec 2048 := BitVec.ofNat 2048 0
  let v₁ : BitVec 2048 := BitVec.ofNat 2048 1
  have hneq : v₀ ≠ v₁ := by
    intro h
    have hb := congrArg (fun v : BitVec 2048 => v.getLsbD 0) h
    have hf : v₀.getLsbD 0 = false := by simp [v₀]
    have ht : v₁.getLsbD 0 = true := by simp [v₁]
    rw [hf, ht] at hb; cases hb
  exact ⟨{ st with regs := { st.regs with _Z := Vector.replicate 32 v₀ } },
    { st with regs := { st.regs with _Z := Vector.replicate 32 v₁ } },
    z_ne_of_v st.regs v₀ v₁ hneq,
    w11FetchLab_low_Z st rfl rfl (Vector.replicate 32 v₀) (Vector.replicate 32 v₁)⟩

/-- Every state in `w11FetchLab.sinv` satisfies `FetchReady w11FetchLab.lab.pubMem`. -/
private def isNonZV : Loc → Bool
  | .z _ => false
  | .vlow _ => false
  | _ => true

private theorem control_no_zv (l : Loc) (hl : l ∈ ArchFacts.translationControlLocs) :
    isNonZV l = true := by
  have h : ArchFacts.translationControlLocs.all isNonZV = true := by decide +kernel
  exact List.all_eq_true.mp h l hl

theorem w11FetchLab_fetchReady :
    ∀ s, w11FetchLab.sinv s → FetchReady w11FetchLab.lab.pubMem s := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s ⟨hmem, hcs, z, hregs⟩
  obtain ⟨c, acc, run, good, -⟩ := CertiFFI.Card.Tests.State.W11.fetch
  have hIn_st : InScope st st.regs._PC acc c := by cases run.tr <;> assumption
  have hsec := IsaWitness.Std.Translate.Proof.scope_security hIn_st
  have hpc_s : s.regs._PC = 0#64 := by rw [hregs]; exact w11_pc
  have hreg_c : c.regime = .Regime_EL20 := by
    have h := w11_cfgRegime
    have hc := hIn_st.cfg
    rw [w11_pc] at hc
    rw [hc] at h
    dsimp only at h
    cases hr : c.regime <;> rw [hr] at h <;> first | rfl | cases h
  -- Build InScope on s via inScope_same_regs_mem + inScope_Z
  let s0 : State := { s with regs := st.regs }
  have hIn_st0 : InScope st 0#64 acc c := w11_pc ▸ hIn_st
  have hIn_s0 : InScope s0 0#64 acc c :=
    IsaWitness.Std.Translate.Proof.inScope_same_regs_mem hIn_st0 rfl hmem
  have hcfg_z : cfgAt (IsaWitness.Std.Kit.Closure.WKeep.W Register._Z z s0) 0#64 =
      cfgAt s0 0#64 := by
    exact (IsaWitness.Export.C2.cfgAtControlLocal s0
      (IsaWitness.Std.Kit.Closure.WKeep.W Register._Z z s0) 0#64 fun l hl => by
        have hno := control_no_zv l hl
        have eq := LocAlg.copy_self l (IsaWitness.Std.Kit.Closure.WKeep.W Register._Z z s0).regs
        cases l with
        | z _ => cases hno
        | vlow _ => cases hno
        | field f => cases f <;> exact eq
        | _ => exact eq)
  have hIn_s : InScope s 0#64 acc c := by
    have hWz : IsaWitness.Std.Kit.Closure.WKeep.W Register._Z z s0 = s := by
      cases s; simp only [s0, IsaWitness.Std.Kit.Closure.WKeep.W, Register._Z] at hregs ⊢
      congr 1; exact hregs.symm
    rw [← hWz]
    exact IsaWitness.ModelIface.Step.Export.UserZScope.inScope_Z z hcfg_z hIn_s0
  obtain ⟨a, ha, haccEq, hIn_a⟩ :=
    IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs.fetchAcc_of_scope run.hacc hIn_s
  have hfa : accessOf acc true = fetchAccess := by
    obtain ⟨_, _, _, rfl, _, hacc', _, _⟩ := IsaWitness.Std.UserView.ifetchAcc_run run.hacc
    exact hacc'
  have hfa_a : accessOf a true = fetchAccess := haccEq.trans hfa
  have hkind_a : a.acctype = .AccessType_IFETCH := by
    rcases hIn_a.kind with h | h | h
    · exact absurd (by simp [accessOf, h]; rfl : (accessOf a true).fetch = false)
        (by rw [hfa_a]; decide)
    · exact h
    · exact absurd (by simp [accessOf, h]; rfl : (accessOf a true).fetch = false)
        (by rw [hfa_a]; decide)
  have hmemOf : memOf s = memOf st := by unfold memOf; rw [hmem]
  have hok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (0x20000, none) := by
    rw [hmemOf, hpc_s]
    unfold okResult
    have htr := good
    unfold CertiFFI.Card.Tests.State.W11.GoodCode at htr
    rw [hfa, w11_pc] at htr
    have hlen := w11_alts_len
    have hc := hIn_st.cfg; rw [w11_pc] at hc
    rw [← CertiFFI.Card.Tests.State.W11.mem] at hlen
    rw [hc] at hlen
    dsimp only at hlen
    cases hne : (translate c (memOf st) fetchAccess 0#64).alts with
    | nil => rw [hne] at hlen; simp at hlen
    | cons alt tl =>
      obtain ⟨hupd, a0, g0, p0, hout⟩ := htr alt (by rw [hne]; exact List.mem_cons_self ..)
      cases tl with
      | nil =>
        cases alt with
        | mk oc up =>
          dsimp only at hout hupd
          subst hout hupd
          rfl
      | cons alt2 tl2 => rw [hne] at hlen; simp at hlen
  have hfn : ({ s with regs := fetchInstrRegs s.regs none } : State) = s := by
    cases s; simp only at hregs ⊢; rw [hregs, fetchInstrRegs_w11_none]
  refine {
    aligned := by rw [hpc_s]; decide
    a64 := by rw [hregs]; exact w11_a64
    legal := by rw [hregs]; exact w11_legal
    el0 := by rw [hregs]; exact w11_el0
    no32 := by rw [hregs]; exact hIn_st.noA32
    secValid := by rw [hregs]; exact hsec.1
    nonSecure := by rw [hregs]; exact hsec.2
    ssOff := by rw [hregs]; exact w11_ssOff
    mdeOff := by rw [hregs]; exact w11_mdeOff
    hdeOff := by rw [hregs]; exact w11_hdeOff
    tlbOff := by rw [hregs]; exact w11_tlbOff
    rmeOff := by rw [hregs]; exact w11_rmeOff
    lse2On := by rw [hregs]; exact w11_lse2On
    tables := fun _ _ _ _ _ _ _ _ => trivial
    inScope := ⟨a, c, 0x20000, none, ha, hkind_a, hreg_c, by rw [hfn, hpc_s]; exact hIn_a, hok,
      fun i hi => by
        obtain ⟨hpres, hmmio⟩ := CertiFFI.Card.Tests.State.W11.backed (0x20000 + i) (by omega)
        refine ⟨hmmio, trivial, ?_⟩
        rw [applyUpdate, hmem]; exact hpres⟩ }

/-- **Non-vacuous discharge of `SFetchPairAt` on `w11FetchLab`**: instantiates
`sFetchPairAt_cyclePubE` with all 5 hypotheses proved (`hS`, `huregs`, `hfetch`, `hinvF`,
`hsinvF`), on the concrete `W11.st` `_Z`-orbit containing distinct low-equivalent states
(`w11FetchLab_distinct`). -/
theorem sFetchPairAt_w11_discharged :
    SFetchPairAt eraseValue w11FetchLab w11FetchLab w11FetchLab (fun _ => True) := by
  refine sFetchPairAt_cyclePubE_ok rfl ?_ w11FetchLab_fetchReady (fun _ _ _ => trivial) ?_
  · intro s₁ s₂ hs
    obtain ⟨_, _, z₁, hr₁⟩ := hs.2.1
    obtain ⟨_, _, z₂, hr₂⟩ := hs.2.2
    rw [hr₁, hr₂]
    exact userContentRegsEq_Z st.regs z₁ z₂
  · intro s t c pa upd ⟨hmem, hcs, z, hregs⟩ hcfg hok htregs htmem htcs
    have hpc_s : s.regs._PC = 0#64 := by rw [hregs]; exact w11_pc
    have hfn : ({ s with regs := fetchInstrRegs s.regs none } : State) = s := by
      cases s; simp only at hregs ⊢; rw [hregs, fetchInstrRegs_w11_none]
    have hc_st : cfgAt st 0#64 = some c := by
      rw [hfn, hpc_s] at hcfg
      have hce : cfgAt s 0#64 = cfgAt st 0#64 := by
        letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
        exact (IsaWitness.Export.C2.cfgAtControlLocal st s 0#64 fun l hl => by
          rw [hregs]
          have hno := control_no_zv l hl
          have eq := LocAlg.copy_self l { st.regs with _Z := z }
          cases l with
          | z _ => cases hno
          | vlow _ => cases hno
          | field f => cases f <;> exact eq
          | _ => exact eq)
      rw [← hce]; exact hcfg
    have hmemOf : memOf s = memOf st := by unfold memOf; rw [hmem]
    have hgp : fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC) = some false := by
      rw [hmemOf, hpc_s]
      have h := w11_gp_false
      rw [hc_st, ← CertiFFI.Card.Tests.State.W11.mem] at h
      exact beq_iff_eq.mp h
    have hupd : upd = none := by
      obtain ⟨c0, acc0, run0, good0, -⟩ := CertiFFI.Card.Tests.State.W11.fetch
      have hIn0 : InScope st st.regs._PC acc0 c0 := by cases run0.tr <;> assumption
      have hc0 := hIn0.cfg; rw [w11_pc] at hc0
      have hcEq : c = c0 := Option.some.inj (hc_st.symm.trans hc0)
      subst hcEq
      letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
      have hfa0 : accessOf acc0 true = fetchAccess := by
        obtain ⟨_, _, _, rfl, _, hacc', _, _⟩ := IsaWitness.Std.UserView.ifetchAcc_run run0.hacc
        exact hacc'
      rw [hmemOf, hpc_s] at hok
      obtain ⟨a0, g0, p0, hsing⟩ :=
        IsaWitness.Std.UserView.okResult_singleton (translate c (memOf st) fetchAccess 0#64)
          pa upd hok
      have hm : { outcome := .ok pa a0 g0 p0, update := upd } ∈
          (translate c (memOf st) fetchAccess 0#64).alts := by
        rw [hsing]; exact List.mem_cons_self ..
      unfold CertiFFI.Card.Tests.State.W11.GoodCode at good0
      rw [hfa0, w11_pc] at good0
      exact (good0 _ hm).1
    refine ⟨?_, htcs.trans hcs, z, ?_⟩
    · rw [htmem, hupd, applyUpdate, hmem]
    · rw [htregs, hgp, hregs, fetchInstrRegs_w11_some_false]

end CertiFFI.Card.Rules.Release.TwoRun
