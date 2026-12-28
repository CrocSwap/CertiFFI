/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchPairHDE
public import CertiFFI.Card.Tests.TwoRun.CycleFetchPairWitness

open IsaWitness.Release.TwoRun (sFetchPairAt_walkPairHDE)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak CertiFFI.Grades
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## Concrete D2049 non-vacuity witnesses -/

/-- `WalkRegsEqHDE` is strictly weaker than `WalkRegsEq`: flipping `EDSCR.PipeAdv` (bit 25)
on `W11.st.regs` satisfies `WalkRegsEqHDE` while refuting `WalkRegsEq`. -/
theorem walkRegsEqHDE_strictly_weaker_witness :
    ∃ r₁ r₂ : Regs,
      WalkCongr.WalkRegsEqHDE r₁ r₂ ∧ ¬WalkCongr.WalkRegsEq r₁ r₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  let r₀ := Register._EDSCR.set 0#32 CertiFFI.Card.Tests.State.W11.st.regs
  let r₁ := Register._EDSCR.set (_update_EDSCR_Type_PipeAdv 0#32 0#1) r₀
  let r₂ := Register._EDSCR.set (_update_EDSCR_Type_PipeAdv 0#32 1#1) r₀
  refine ⟨r₁, r₂, ?_, ?_⟩
  · have h1 := WalkCongr.walkRegsEqHDE_set_pipeAdv r₀ 0#1
    have h2 := WalkCongr.walkRegsEqHDE_set_pipeAdv r₀ 1#1
    have heq : Register._EDSCR.set (Register._EDSCR.get r₁) r₂ = r₁ := by
      simp only [r₁, r₂, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set, ite_true]
      cases r₀; congr 1; funext k; simp only [RegMap.set]; split <;> rfl
    exact ⟨by rw [heq]; exact WalkCongr.walkRegsEq_refl r₁,
      by change _get_EDSCR_Type_HDE (_update_EDSCR_Type_PipeAdv 0#32 0#1) =
            _get_EDSCR_Type_HDE (_update_EDSCR_Type_PipeAdv 0#32 1#1); decide,
      by change WalkCongr.edscrNonHalted (_update_EDSCR_Type_PipeAdv 0#32 0#1) =
            WalkCongr.edscrNonHalted (_update_EDSCR_Type_PipeAdv 0#32 1#1); decide⟩
  · intro hwe
    have h32 := hwe.b32 ._EDSCR (by decide)
    have hbit : _get_EDSCR_Type_PipeAdv (r₁.bank_BitVec_32 ._EDSCR) =
        _get_EDSCR_Type_PipeAdv (r₂.bank_BitVec_32 ._EDSCR) := congrArg _get_EDSCR_Type_PipeAdv h32
    have h0 : _get_EDSCR_Type_PipeAdv (r₁.bank_BitVec_32 ._EDSCR) = 0#1 := by decide
    have h1 : _get_EDSCR_Type_PipeAdv (r₂.bank_BitVec_32 ._EDSCR) = 1#1 := by decide
    rw [h0, h1] at hbit
    exact absurd hbit (by decide)

/-- Non-vacuity witness for `sFetchPairAt_walkPairHDE`: concrete EL2&0 `w11FetchLab` state pair
where `s₁` and `s₂` differ in secret `_Z[0]`, satisfy `SLow w11FetchLab s₁ s₂` and
`WalkRegsEqHDE s₁.regs s₂.regs`, and produce concrete paired `__FetchInstr` transitions. -/
theorem sFetchPairAt_walkPairHDE_nonvacuous :
    ∃ (s₁ s₂ : State), s₁.regs ≠ s₂.regs ∧ SLow w11FetchLab s₁ s₂ ∧
      WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs ∧
      ∃ (w : BitVec 32) (t₁ t₂ : State) (es₁ es₂ : List Event),
        (__FetchInstr s₁.regs._PC : SailM (__InstrEnc × BitVec 32)) s₁ = .ok (.__A64, w) t₁ ∧
        (__FetchInstr s₂.regs._PC : SailM (__InstrEnc × BitVec 32)) s₂ = .ok (.__A64, w) t₂ ∧
        t₁.events.toList = s₁.events.toList ++ es₁ ∧
        t₂.events.toList = s₂.events.toList ++ es₂ ∧
        es₁.map eraseValue = es₂.map eraseValue ∧
        SLow w11FetchLab t₁ t₂ ∧ WalkCongr.WalkRegsEqHDE t₁.regs t₂.regs := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨s₁, s₂, hne, hslow⟩ := w11FetchLab_distinct
  have hw : WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs := by
    obtain ⟨_, _, z₁, hr₁⟩ := hslow.2.1
    obtain ⟨_, _, z₂, hr₂⟩ := hslow.2.2
    refine WalkCongr.walkRegsEqHDE_of_walkRegsEq ?_
    rw [hr₁, hr₂]
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hsinvF : ∀ s t (c : Cfg) pa upd, w11FetchLab.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState →
      w11FetchLab.sinv t := by
    intro s t c pa upd hs hcfg hok htregs htmem htcs
    have hfr := w11FetchLab_fetchReady s hs
    obtain ⟨acc, c', pa', upd', hacc, hif, hreg, hI, hok', hcode⟩ := hfr.inScope
    have hcEq : c' = c := Option.some.inj (hI.cfg.symm.trans hcfg)
    subst hcEq
    have hpairEq : (pa', upd') = (pa, upd) := Option.some.inj (hok'.symm.trans hok)
    cases hpairEq
    have htab : ∀ a ∈ (translate c' (memOf s) fetchAccess s.regs._PC).reads,
        ∀ i < 8, w11FetchLab.lab.pubMem (a + i) := fun _ _ _ _ => trivial
    obtain ⟨w, t', _, _, _, hrun, _, _, _, _, ht'regs, _, ht'cs, _, _, ht'mem, _⟩ :=
      fetchInstr_pair_weakHDE rfl hfr.aligned hfr.a64 hfr.a64 hfr.legal hfr.legal hfr.el0 hfr.el0
        hfr.no32 hfr.no32 hfr.secValid hfr.secValid hfr.nonSecure hfr.nonSecure hfr.ssOff
        hfr.ssOff hacc hacc hreg hfr.mdeOff hfr.hdeOff hfr.tlbOff hfr.rmeOff
        (WalkCongr.walkRegsEqHDE_refl s.regs) rfl rfl (fun _ _ => rfl) htab hif hI hI
        hfr.lse2On hfr.lse2On hok' hcode
    have hself : SLow w11FetchLab s s :=
      ⟨⟨fun l _ => LocAlg.copy_self l s.regs, rfl, rfl, fun _ _ => rfl, trivial, trivial⟩, hs, hs⟩
    have hdis := sFetchPairAt_w11_discharged s s hself
    unfold SPairAt at hdis
    rw [hrun] at hdis
    obtain ⟨hmem', hcs', z', hregs'⟩ := hdis.2.2.2.1
    exact ⟨htmem.trans (ht'mem.symm.trans hmem'), htcs.trans (ht'cs.symm.trans hcs'), z',
      htregs.trans (ht'regs.symm.trans hregs')⟩
  obtain ⟨w, t₁, t₂, es₁, es₂, h1, h2, he1, he2, heq, htslow, htw⟩ :=
    sFetchPairAt_walkPairHDE (S := w11FetchLab) cyclePubE_pc
      w11FetchLab_fetchReady (fun _ _ _ => trivial) hsinvF hslow hw
  exact ⟨s₁, s₂, hne, hslow, hw, w, t₁, t₂, es₁, es₂, h1, h2, he1, he2, heq, htslow, htw⟩

end CertiFFI.Card.Rules.Release.TwoRun
