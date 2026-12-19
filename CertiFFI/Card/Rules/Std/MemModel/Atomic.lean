/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Export.InstructionData.DRFSC
public import CertiFFI.Card.Rules.Std.MemModel.Interface.RunMTX
public section
/-!
# Lane CO stage C2: atomicity of `rmw` pairs (cat level, any carrier)

For a multi-PE EL0 execution (`DRFSC.MultiPEExec`) that is `Cat.Consistent`:

* `rmw_no_intervening` (C2.1): if no same-thread write to the location lies strictly between the
  pair in `po` (`NoPoInterveningWrite`), then no write intervenes in `co` between the read's
  source and the write (`¬ (fr r w' ∧ co w' w)`). This is `aarch64.cat:177` (`atomic`) with its
  internal-bypass exception (`fri; [Exp & W]; coi`) excluded by `coWM`.
* `rmw_reads_co_pred` (C2.2): the read reads from the immediate `co`-predecessor of the write.

Both apply to load-exclusive/store-exclusive pairs (`lxsx`) and LSE atomics (`amo`) alike, since
both are `rmw`.
-/

namespace CertiFFI.Card.Rules.Std.MemModel.Atomic
open IsaWitness.Std.MemModel
set_option autoImplicit false

variable {E : Type} {v : Variant} {ex : CandidateExec E}

private theorem locRel_symm' {a b : E} (h : ex.locRel v a b) : ex.locRel v b a := by
  cases hm : v.mixed <;> simp [CandidateExec.locRel, hm] at h ⊢
  · simp [Event.sameExactLoc] at h ⊢
    cases h1 : (ex.ev a).loc <;> cases h2 : (ex.ev b).loc <;> simp_all
  · simp [Event.overlapsLoc] at h ⊢
    cases h1 : (ex.ev a).loc <;> cases h2 : (ex.ev b).loc <;> simp_all

private theorem m_of_r' {a : E} (h : ex.R a) : ex.M a := by
  simp only [CandidateExec.M, CandidateExec.setOf, Event.isM, Bool.or_eq_true]
  exact Or.inl h

private theorem m_of_w' {a : E} (h : ex.W a) : ex.M a := by
  simp only [CandidateExec.M, CandidateExec.setOf, Event.isM, Bool.or_eq_true]
  exact Or.inr h

private theorem not_r_and_w' {a : E} (hr : ex.R a) (hw : ex.W a) : False := by
  simp only [CandidateExec.R, CandidateExec.W, CandidateExec.setOf,
    Event.isR, Event.isW] at hr hw
  cases hk : (ex.ev a).kind <;> simp [hk] at hr hw

private theorem sameLoc_of_locRel' (hmp : DRFSC.MultiPEExec v ex) {a b : E}
    (ha : ex.M a) (hb : ex.M b) (hloc : ex.locRel v a b) : Cat.sameLoc v ex a b :=
  Or.inl ⟨b, ⟨a, ⟨rfl, ⟨Or.inl (Or.inl ha), fun h => hmp.no_tag a h.1⟩⟩, hloc⟩,
    ⟨rfl, ⟨Or.inl (Or.inl hb), fun h => hmp.no_tag b h.1⟩⟩⟩

private theorem intRel_trans' {a b c : E} (h1 : ex.intRel a b) (h2 : ex.intRel b c) :
    ex.intRel a c :=
  ⟨h1.1, h1.2.trans h2.2⟩

private theorem intRel_symm' {a b : E} (h : ex.intRel a b) : ex.intRel b a :=
  ⟨h.2 ▸ h.1, h.2.symm⟩

/-- `[Exp & W] w1; po & same-loc; [Exp & W] w2` is in `poWM`. -/
private theorem poWM_ww (hmp : DRFSC.MultiPEExec v ex) {w1 w2 : E} (h1 : ex.W w1) (h2 : ex.W w2)
    (hpo : ex.po w1 w2) (hloc : ex.locRel v w1 w2) : Cat.poWM v ex w1 w2 :=
  .inr ⟨w2, ⟨w1, ⟨rfl, hmp.all_exp_m w1 (m_of_w' h1), h1⟩,
    hpo, sameLoc_of_locRel' hmp (m_of_w' h1) (m_of_w' h2) hloc⟩,
    rfl, hmp.all_exp_m w2 (m_of_w' h2), h2⟩

/-- `[Exp & W] w; po & same-loc; [Exp & R] r` is in `poWM`. -/
private theorem poWM_wr (hmp : DRFSC.MultiPEExec v ex) {w r : E} (h1 : ex.W w) (h2 : ex.R r)
    (hpo : ex.po w r) (hloc : ex.locRel v w r) : Cat.poWM v ex w r :=
  .inl (.inl ⟨r, ⟨w, ⟨rfl, hmp.all_exp_m w (m_of_w' h1), h1⟩,
    hpo, sameLoc_of_locRel' hmp (m_of_w' h1) (m_of_r' h2) hloc⟩,
    rfl, hmp.all_exp_m r (m_of_r' h2), h2⟩)

/-- `[Exp & R] r; po & same-loc; [Exp & W] w` is in `poRW`. -/
private theorem poRW_rw (hmp : DRFSC.MultiPEExec v ex) {r w : E} (h1 : ex.R r) (h2 : ex.W w)
    (hpo : ex.po r w) (hloc : ex.locRel v r w) : Cat.poRW v ex r w :=
  .inl (.inl ⟨w, ⟨r, ⟨rfl, hmp.all_exp_m r (m_of_r' h1), h1⟩,
    hpo, sameLoc_of_locRel' hmp (m_of_r' h1) (m_of_w' h2) hloc⟩,
    rfl, hmp.all_exp_m w (m_of_w' h2), h2⟩)

/-- **C2.1**: no write intervenes in `co` between an `rmw` read's source and its write, when no
same-thread write to the location lies between them in `po`. -/
theorem rmw_no_intervening (hmp : DRFSC.MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) {r w : E} (hrmw : ex.rmw r w)
    (hnone : Conformance.NoPoInterveningWrite v ex r w) :
    ∀ w', ¬ (ex.fr r w' ∧ ex.co w' w) := by
  intro w' ⟨hfr, hco⟩
  have hviol : ¬ Cat.atomicViolations ex r w := fun h => hc.atomic r w h
  have hlhs : rInter ex.rmw (rComp ex.fr ex.co) r w := ⟨hrmw, w', hfr, hco⟩
  have hbyp : rInter (rComp (rComp (rIdOn ex.Exp) ex.rmw) (rIdOn ex.Exp))
      (rComp (rComp ex.fri (rIdOn (sInter ex.Exp ex.W))) ex.coi) r w :=
    Classical.byContradiction fun hn => hviol ⟨hlhs, hn⟩
  obtain ⟨_, y, ⟨z, hfri, hzy, hzexp⟩, hcoi⟩ := hbyp
  subst hzy
  obtain ⟨hfrz, hintrz⟩ := hfri
  obtain ⟨hcoz, hintzw⟩ := hcoi
  obtain ⟨hRr, hWw, hpo_rw, hloc_rw⟩ := hwf.rmw_type r w hrmw
  have hWz : ex.W z := hzexp.2
  -- location of `z`
  obtain ⟨w0, hrf0, hco0⟩ := hfrz
  have hloc_0r := (hwf.rf_type _ _ hrf0).2.2
  have hloc_0z := (hwf.co_loc _ _ hco0).2.2
  have hloc_rz : ex.locRel v r z :=
    hmp.locRel_trans _ _ _ (locRel_symm' hloc_0r) hloc_0z
  have hloc_zw : ex.locRel v z w := (hwf.co_loc _ _ hcoz).2.2
  -- `r` before `z` in `po`
  have hne_rz : r ≠ z := fun h => by subst h; exact not_r_and_w' hRr hWz
  have hpo_rz : ex.po r z := by
    rcases hmp.po_total_int r z hintrz (hmp.all_exp_m r (m_of_r' hRr)) (m_of_r' hRr)
      (hmp.all_exp_m z (m_of_w' hWz)) (m_of_w' hWz) hne_rz with h | h
    · exact h
    · exact (hc.coWM z ⟨r, poWM_wr hmp hWz hRr h (locRel_symm' hloc_rz),
        .inl ⟨w0, hrf0, hco0⟩⟩).elim
  -- `z` before `w` in `po`
  have hne_zw : z ≠ w := fun h => by subst h; exact hwf.co_irrefl _ hcoz
  have hpo_zw : ex.po z w := by
    rcases hmp.po_total_int z w hintzw (hmp.all_exp_m z (m_of_w' hWz)) (m_of_w' hWz)
      (hmp.all_exp_m w (m_of_w' hWw)) (m_of_w' hWw) hne_zw with h | h
    · exact h
    · exact (hc.coWM w ⟨z, poWM_ww hmp hWw hWz h (locRel_symm' hloc_zw), .inr hcoz⟩).elim
  exact hnone z hpo_rz hpo_zw hWz hloc_rz

private theorem ob_of_rmw {r w : E} (hr : ex.Exp r ∧ ex.M r) (hw : ex.Exp w ∧ ex.M w)
    (h : ex.rmw r w) : Cat.ob v ex r w :=
  Theorems.ob_of_hwReqs (Or.inl (TransGen.single (Or.inl (TransGen.single
    (Or.inr (Or.inr (Or.inl (Or.inl ⟨w, ⟨r, ⟨rfl, hr⟩, h⟩, ⟨rfl, hw⟩⟩))))))))

private theorem ob_of_ext_rf {a b : E} (ha : ex.Exp a ∧ ex.M a) (hb : ex.Exp b ∧ ex.M b)
    (h : ex.rf a b) (hext : ex.extRel a b) : Cat.ob v ex a b :=
  Theorems.ob_of_obs (Or.inl ⟨b, Or.inl ⟨b, ⟨a, ⟨rfl, ha⟩, ⟨h, hext⟩⟩, ⟨rfl, hb⟩⟩, Or.inr rfl⟩)

private theorem ob_of_ext_ca {a b : E} (ha : ex.Exp a ∧ ex.M a) (hb : ex.Exp b ∧ ex.M b)
    (h : ex.ca a b) (hext : ex.extRel a b) : Cat.ob v ex a b :=
  Theorems.ob_of_obs (Or.inl ⟨b, Or.inr ⟨b, ⟨a, ⟨rfl, ha⟩, ⟨h, hext⟩⟩, ⟨rfl, hb⟩⟩, Or.inr rfl⟩)

/-- **C2.2**: the read of an `rmw` pair reads from the immediate `co`-predecessor of its write. -/
theorem rmw_reads_co_pred (hmp : DRFSC.MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) {r w : E} (hrmw : ex.rmw r w)
    (hnone : Conformance.NoPoInterveningWrite v ex r w) {w0 : E} (hrf : ex.rf w0 r) :
    ex.co w0 w ∧ ∀ w', ex.co w0 w' → ¬ ex.co w' w := by
  refine ⟨?_, fun w' h1 h2 => rmw_no_intervening hmp hwf hc hrmw hnone w' ⟨⟨w0, hrf, h1⟩, h2⟩⟩
  obtain ⟨hRr, hWw, hpo_rw, hloc_rw⟩ := hwf.rmw_type r w hrmw
  obtain ⟨hW0, _, hloc_0r⟩ := hwf.rf_type w0 r hrf
  have hloc_0w : ex.locRel v w0 w := hmp.locRel_trans _ _ _ hloc_0r hloc_rw
  have hEr : ex.Exp r ∧ ex.M r := ⟨hmp.all_exp_m r (m_of_r' hRr), m_of_r' hRr⟩
  have hEw : ex.Exp w ∧ ex.M w := ⟨hmp.all_exp_m w (m_of_w' hWw), m_of_w' hWw⟩
  have hE0 : ex.Exp w0 ∧ ex.M w0 := ⟨hmp.all_exp_m w0 (m_of_w' hW0), m_of_w' hW0⟩
  have hporw : Cat.poRW v ex r w :=
    .inl (.inr ⟨w, ⟨r, ⟨rfl, hEr.1, hRr⟩, hrmw⟩, rfl, hEw.1, hWw⟩)
  have hne : w0 ≠ w := fun h => by subst h; exact hc.coRW r ⟨w0, hporw, hrf⟩
  rcases hwf.co_total_same_loc w0 w hW0 hWw hloc_0w hne with h | hback
  · exact h
  · exfalso
    have hint_rw : ex.intRel r w := hmp.po_int r w hpo_rw
    by_cases hint0 : ex.intRel w0 r
    · have hne0r : w0 ≠ r := fun h => by subst h; exact not_r_and_w' hRr hW0
      rcases hmp.po_total_int w0 r hint0 hE0.1 hE0.2 hEr.1 hEr.2 hne0r with h | h
      · -- `w0` po `r` po `w`, and `w` co `w0`: coWM
        have hpo0w : ex.po w0 w := hmp.po_trans _ _ _ h hpo_rw
        exact hc.coWM w0 ⟨w, poWM_ww hmp hW0 hWw hpo0w hloc_0w, .inr hback⟩
      · -- `r` po `w0` and `w0` rf `r`: coRW
        exact hc.coRW r ⟨w0, poRW_rw hmp hRr hW0 h (locRel_symm' hloc_0r), hrf⟩
    · have hob1 : Cat.ob v ex w0 r := ob_of_ext_rf hE0 hEr hrf hint0
      have hob2 : Cat.ob v ex r w := ob_of_rmw hEr hEw hrmw
      have hext_w0 : ex.extRel w w0 := fun hi =>
        hint0 (intRel_symm' (intRel_trans' hint_rw hi))
      have hob3 : Cat.ob v ex w w0 := ob_of_ext_ca hEw hE0 (.inr hback) hext_w0
      exact hc.external w0 (Theorems.ob_trans hob1 (Theorems.ob_trans hob2 hob3))

end CertiFFI.Card.Rules.Std.MemModel.Atomic
