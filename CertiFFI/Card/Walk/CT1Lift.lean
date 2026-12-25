/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.TwoRunTable
public import CertiFFI.Card.Walk.Region
public import CertiFFI.Grades.Interface.CT1
public import CertiFFI.Grades.Interface.CT2

/-!
# `CertiFFI.Card.Walk.CT1Lift`: generic CT1 DIT-window and call-graph lift (D2920 Phase 3)

Generic machinery lifting per-function `TwoRunTable.CT1ListingSpec` certificates across:
1. Single-step and multi-step `PSTATE.DIT` preservation (`DitPreserving`, `dit_preserved_runG`,
   `dit_preserved_regionRun`), discharging the active-DIT invariant at every step inside a window.
2. Multi-function call-graph aggregation (`CT1KernelCert`): combines any finite list of validated
   `Listing.Text` functions (e.g., an entire zero-alloc CT kernel call graph) into a single
   word-lookup certificate proving `classifyWord = some _`, `isSveSmeWord = false`,
   `isSveSmeWordV2 = false`, `isFpSimdWord = false`, `notDiv`, and `isDitWord = true` for every
   executed instruction in the image.
3. Direct bridges to `CertiFFI.Grades.CT1Spec`, `CT1G`, `runUsesFpSimd` (vacuous false -> CT2.R3),
   `runNoSveSme` / `runNoSveSmeV2` (true -> CT2.R4), `Region.RelContract`, and `CT0ClaimV`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.CT1Lift
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle
open CertiFFI.Grades
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Walk.TwoRunTable
open CertiFFI.Card.Walk.Region
set_option autoImplicit false

/-! ## 1. `PSTATE.DIT` preservation across step relations and runs -/

/-- A step relation preserves `PSTATE.DIT = b` whenever it starts from an invariant state. -/
def DitPreserving (step : State → State → Prop) (inv : State → Prop) (b : BitVec 1) : Prop :=
  ∀ s t, inv s → s.regs.PSTATE.DIT = b → step s t → inv t ∧ t.regs.PSTATE.DIT = b

/-- Inductive `PSTATE.DIT` preservation across `RunG step n s t`. -/
theorem dit_preserved_runG {step : State → State → Prop} {inv : State → Prop} {b : BitVec 1}
    (hpres : DitPreserving step inv b) :
    ∀ {n : Nat} {s t : State}, inv s → s.regs.PSTATE.DIT = b → RunG step n s t →
      inv t ∧ t.regs.PSTATE.DIT = b
  | 0, _, _, hs, hd, .zero _ => ⟨hs, hd⟩
  | _ + 1, _, _, hs, hd, .succ hstep hrest =>
    let ⟨hu, hdu⟩ := hpres _ _ hs hd hstep
    dit_preserved_runG hpres hu hdu hrest

/-- Inductive `PSTATE.DIT` preservation across `Grades.RunNBeforeHalt step halted k s m obs`. -/
theorem dit_preserved_runNBeforeHalt {step : StepRel} {halted inv : State → Prop} {b : BitVec 1}
    (hpres : DitPreserving step inv b) :
    ∀ {k : Nat} {s m : State} {obs : TraceObs},
      inv s → s.regs.PSTATE.DIT = b → RunNBeforeHalt step halted k s m obs →
      inv m ∧ m.regs.PSTATE.DIT = b
  | 0, _, _, _, hs, hd, .zero _ => ⟨hs, hd⟩
  | _ + 1, _, _, _, hs, hd, .succ _ hstep hrest =>
    let ⟨hu, hdu⟩ := hpres _ _ hs hd hstep
    dit_preserved_runNBeforeHalt hpres hu hdu hrest

/-! ## 2. Code-image aggregation across a finite list of validated listings (`CT1KernelCert`) -/

/-- Flatten a single `Listing.Text` into its `(pc, word)` image pairs. -/
def textImagePairs (t : Listing.Text) : List (BitVec 64 × BitVec 32) :=
  (List.range t.count).map fun (i : Nat) => (t.addr (i : Int), t.words i)

/-- Flatten a finite call graph of listings into a single `(pc, word)` code image. -/
def kernelImagePairs (fns : List Listing.Text) : List (BitVec 64 × BitVec 32) :=
  fns.flatMap textImagePairs

/-- Every `(pc, w)` entry in `textImagePairs t` comes from some index `i < t.count`. -/
theorem mem_textImagePairs {t : Listing.Text} {p : BitVec 64 × BitVec 32}
    (h : p ∈ textImagePairs t) : ∃ i < t.count, p = (t.addr (i : Int), t.words i) := by
  unfold textImagePairs at h
  rw [List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

/-- Any `lookupWord img pc = some w` witnesses membership `(pc, w) ∈ img`. -/
theorem lookupWord_mem : ∀ {img : List (BitVec 64 × BitVec 32)} {pc : BitVec 64} {w : BitVec 32},
    lookupWord img pc = some w → (pc, w) ∈ img
  | [], _, _, h => by simp [lookupWord] at h
  | (a, w0) :: rest, pc, w, h => by
    unfold lookupWord at h
    by_cases heq : (a == pc) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have ha : a = pc := beq_iff_eq.mp heq
      subst ha; subst h
      exact List.mem_cons_self
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (lookupWord_mem h)

/-- Multi-function CT1 certificate: every function in `fns` satisfies `CT1ListingSpec`. -/
structure CT1KernelCert (fns : List Listing.Text) : Prop where
  allSpec : ∀ t ∈ fns, CT1ListingSpec t

/-- Empty `CT1KernelCert` base case (for linear O(N) bundle builds via `ct1KernelCert_cons`). -/
theorem ct1KernelCert_nil : CT1KernelCert [] :=
  ⟨fun _ h => by cases h⟩

/-- Construct `CT1KernelCert` for a single function from its `CT1ListingSpec`. -/
theorem ct1KernelCert_singleton {t : Listing.Text} (h : CT1ListingSpec t) :
    CT1KernelCert [t] :=
  ⟨fun t' ht' => by
    obtain rfl := List.mem_singleton.mp ht'
    exact h⟩

/-- Append two `CT1KernelCert` collections (composing sub-modules / function groups). -/
theorem ct1KernelCert_append {xs ys : List Listing.Text}
    (hx : CT1KernelCert xs) (hy : CT1KernelCert ys) :
    CT1KernelCert (xs ++ ys) :=
  ⟨fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact hx.allSpec t h
    · exact hy.allSpec t h⟩

/-- Cons a validated function onto a `CT1KernelCert` collection. -/
theorem ct1KernelCert_cons {t : Listing.Text} {rest : List Listing.Text}
    (ht : CT1ListingSpec t) (hrest : CT1KernelCert rest) :
    CT1KernelCert (t :: rest) :=
  ⟨fun t' hmem => by
    rcases List.mem_cons.mp hmem with rfl | h
    · exact ht
    · exact hrest.allSpec t' h⟩

/-- Every `(pc, w)` pair in `kernelImagePairs fns` is admitted by `classifyWord`. -/
theorem CT1KernelCert.mem_admissible {fns : List Listing.Text} (hc : CT1KernelCert fns)
    {pc : BitVec 64} {w : BitVec 32} (hmem : (pc, w) ∈ kernelImagePairs fns) :
    ∃ c : CT1Class, classifyWord w = some c := by
  unfold kernelImagePairs at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨t, ht, hpt⟩ := hmem
  obtain ⟨i, hi, heq⟩ := mem_textImagePairs hpt
  have hw : w = t.words i := congrArg Prod.snd heq
  rw [hw]
  exact (hc.allSpec t ht).classAt hi

/-- Every word looked up in `kernelImagePairs fns` is admitted by `classifyWord`. -/
theorem CT1KernelCert.lookup_admissible {fns : List Listing.Text} (hc : CT1KernelCert fns)
    {pc : BitVec 64} {w : BitVec 32} (hl : lookupWord (kernelImagePairs fns) pc = some w) :
    ∃ c : CT1Class, classifyWord w = some c :=
  hc.mem_admissible (lookupWord_mem hl)

/-- Every word looked up in `kernelImagePairs fns` is non-SVE/SME (V1). -/
theorem CT1KernelCert.lookup_noSveSme {fns : List Listing.Text} (hc : CT1KernelCert fns)
    {pc : BitVec 64} {w : BitVec 32} (hl : lookupWord (kernelImagePairs fns) pc = some w) :
    isSveSmeWord w = false := by
  obtain ⟨_, hcls⟩ := hc.lookup_admissible hl
  exact classifyWord_noSveSme hcls

/-- Every word looked up in `kernelImagePairs fns` is non-SVE/SME (V2, incl. SME data-proc). -/
theorem CT1KernelCert.lookup_noSveSmeV2 {fns : List Listing.Text} (hc : CT1KernelCert fns)
    {pc : BitVec 64} {w : BitVec 32} (hl : lookupWord (kernelImagePairs fns) pc = some w) :
    isSveSmeWordV2 w = false := by
  obtain ⟨_, hcls⟩ := hc.lookup_admissible hl
  exact classifyWord_noSveSmeV2 hcls

/-- Every word looked up in `kernelImagePairs fns` is non-FP/SIMD (CT2.R3 vacuity). -/
theorem CT1KernelCert.lookup_noFpSimd {fns : List Listing.Text} (hc : CT1KernelCert fns)
    {pc : BitVec 64} {w : BitVec 32} (hl : lookupWord (kernelImagePairs fns) pc = some w) :
    isFpSimdWord w = false := by
  obtain ⟨_, hcls⟩ := hc.lookup_admissible hl
  exact classifyWord_noFpSimd hcls

/-- Every word looked up in `kernelImagePairs fns` is not `UDIV`/`SDIV`. -/
theorem CT1KernelCert.lookup_notDiv {fns : List Listing.Text} (hc : CT1KernelCert fns)
    {pc : BitVec 64} {w : BitVec 32} (hl : lookupWord (kernelImagePairs fns) pc = some w) :
    (w &&& 0x7fe0f800#32) ≠ 0x1ac00800#32 := by
  obtain ⟨_, hcls⟩ := hc.lookup_admissible hl
  exact classifyWord_notDiv hcls

/-- Every word looked up in `kernelImagePairs fns` refines `isDitWord w = true`. -/
theorem CT1KernelCert.lookup_isDitWord {fns : List Listing.Text} (hc : CT1KernelCert fns)
    {pc : BitVec 64} {w : BitVec 32} (hl : lookupWord (kernelImagePairs fns) pc = some w) :
    isDitWord w = true := by
  obtain ⟨_, hcls⟩ := hc.lookup_admissible hl
  exact classifyWord_isDitWord hcls

private def disjointMaskPair (m1 v1 m2 v2 : BitVec 32) : Bool :=
  ((v1 &&& (m1 &&& m2)) != (v2 &&& (m1 &&& m2)))

private theorem disjointMaskPair_sound {m1 v1 m2 v2 w : BitVec 32}
    (hd : disjointMaskPair m1 v1 m2 v2 = true)
    (h1 : (w &&& m1) = v1) : (w &&& m2) ≠ v2 := by
  intro h2
  have h12 : (v1 &&& (m1 &&& m2)) = (v2 &&& (m1 &&& m2)) := by
    rw [← h1, ← h2]
    ext i hi
    simp only [BitVec.getElem_and]
    cases w[i] <;> cases m1[i] <;> cases m2[i] <;> rfl
  unfold disjointMaskPair at hd
  rw [h12] at hd
  simp at hd

private theorem nonEnvelope_rules_disjoint_pac_sys :
    allClassRules.all (fun r =>
      (r.cls == .envelope) ||
      (disjointMaskPair r.mask r.matchVal 0x5fff0000#32 0x5ac10000#32 &&
       disjointMaskPair r.mask r.matchVal 0xffc00000#32 0xd5000000#32)) = true := by
  decide +kernel

/-- After D2932 (`isPacAut` fixed to `opcode2 = 00001`), every non-envelope word admitted by
`TwoRunTable.classifyWord` (all 66 signed narrow DIT rows incl. `REV`/`REV16`/`REV32`/`RBIT` +
`publicConst` + `publicAddr` + `control`) satisfies tightened `Grades.isDitWordV2 w = true`. -/
theorem classifyWord_isDitWordV2_of_nonEnvelope {w : BitVec 32} {c : CT1Class}
    (h : classifyWord w = some c) (hne : c ≠ .envelope) :
    isDitWordV2 w = true := by
  have hsve2 := classifyWord_noSveSmeV2 h
  have hdiv := classifyWord_notDiv h
  have hdit1 := classifyWord_isDitWord h
  have hsve1 := classifyWord_noSveSme h
  unfold classifyWord at h
  cases hfind : allClassRules.find? (fun r => r.matches w) with
  | none => simp [hfind] at h
  | some r =>
    simp only [hfind, Option.map_some, Option.some.injEq] at h
    have hrMem : r ∈ allClassRules := List.mem_of_find?_eq_some hfind
    have hrMatch : r.matches w = true :=
      List.find?_some (p := fun x : ClassRule => x.matches w) hfind
    have hmask : (w &&& r.mask) = r.matchVal := by
      unfold ClassRule.matches at hrMatch
      rw [Bool.and_eq_true, beq_iff_eq] at hrMatch
      exact hrMatch.1
    have hdisj := List.all_eq_true.mp nonEnvelope_rules_disjoint_pac_sys r hrMem
    have hnotEnv : (r.cls == .envelope) = false := beq_false_of_ne (h ▸ hne)
    simp only [hnotEnv, Bool.false_or, Bool.and_eq_true] at hdisj
    have hnpac : (w &&& 0x5fff0000#32) ≠ 0x5ac10000#32 :=
      disjointMaskPair_sound hdisj.1 hmask
    have hnsys : (w &&& 0xffc00000#32) ≠ 0xd5000000#32 :=
      disjointMaskPair_sound hdisj.2 hmask
    have hdivF : ((w &&& 0x7fe0f800#32) == 0x1ac00800#32) = false := beq_false_of_ne hdiv
    have hpacF : ((w &&& 0x5fff0000#32) == 0x5ac10000#32) = false := beq_false_of_ne hnpac
    have hsysF : ((w &&& 0xffc00000#32) == 0xd5000000#32) = false := beq_false_of_ne hnsys
    unfold isDitWord at hdit1
    simp only [hsve1, hdivF, Bool.false_eq_true, ↓reduceIte] at hdit1
    unfold isDitWordV2
    simp only [hsve2, hdivF, hpacF, hsysF, Bool.false_and, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    exact hdit1

/-- Every non-envelope word looked up in `kernelImagePairs fns` satisfies `isDitWordV2 w = true`. -/
theorem CT1KernelCert.lookup_isDitWordV2_of_nonEnvelope {fns : List Listing.Text}
    (hc : CT1KernelCert fns) {pc : BitVec 64} {w : BitVec 32}
    (hl : lookupWord (kernelImagePairs fns) pc = some w)
    (hne : classifyWord w ≠ some .envelope) :
    isDitWordV2 w = true := by
  obtain ⟨c, hcls⟩ := hc.lookup_admissible hl
  exact classifyWord_isDitWordV2_of_nonEnvelope hcls
    (fun hcEnv => hne (hcls.trans (congrArg some hcEnv)))

/-! ## 3. Automatic CT2.R3 (no FP/SIMD) and CT2.R4 (no SVE/SME V1/V2) run certificates -/

/-- Any run whose executed PCs lie in `kernelImagePairs fns` never executes FP/SIMD (CT2.R3). -/
theorem CT1KernelCert.not_runUsesFpSimd {fns : List Listing.Text} (hc : CT1KernelCert fns)
    {obs : TraceObs} : ¬ runUsesFpSimd (kernelImagePairs fns) obs := by
  rintro ⟨c, _, w, hl, hfp⟩
  have hno := hc.lookup_noFpSimd hl
  rw [hno] at hfp
  exact Bool.noConfusion hfp

/-- Any run whose executed PCs all resolve in `kernelImagePairs fns` satisfies `runNoSveSme`. -/
theorem CT1KernelCert.runNoSveSme_of_obs {fns : List Listing.Text} (hc : CT1KernelCert fns)
    {obs : TraceObs}
    (hobs : ∀ c ∈ obs, ∃ w, lookupWord (kernelImagePairs fns) c.1 = some w) :
    runNoSveSme (kernelImagePairs fns) obs := by
  intro c hcm
  obtain ⟨w, hl⟩ := hobs c hcm
  exact ⟨w, hl, hc.lookup_noSveSme hl⟩

/-- Any run whose executed PCs all resolve in `kernelImagePairs fns` satisfies `runNoSveSmeV2`. -/
theorem CT1KernelCert.runNoSveSmeV2_of_obs {fns : List Listing.Text} (hc : CT1KernelCert fns)
    {obs : TraceObs}
    (hobs : ∀ c ∈ obs, ∃ w, lookupWord (kernelImagePairs fns) c.1 = some w) :
    runNoSveSmeV2 (kernelImagePairs fns) obs := by
  intro c hcm
  obtain ⟨w, hl⟩ := hobs c hcm
  exact ⟨w, hl, hc.lookup_noSveSmeV2 hl⟩

/-! ## 4. Direct lift to `Grades.CT1Spec`, `Region.RelContract`, and `CT0ClaimV` -/

/-- Lift `CT0Return` + `CT1KernelCert` + active `PSTATE.DIT = 1` invariant to canonical
`CertiFFI.Grades.CT1Spec` when the entire kernel runs inside `win`. -/
theorem ct1Spec_of_kernelCert
    {cfg : GradeConfig} {fns : List Listing.Text} {win : PCWindow}
    {step : StepRel} {pub : List Loc} {pubMem : Nat → Prop}
    {inv : State → Prop} {retPC : BitVec 64}
    (hcfg : GradeConfig.Admissible cfg)
    (hditCfg : cfg.dit = true)
    (hct0 : CT0Return step pub pubMem inv retPC)
    (hcert : CT1KernelCert fns)
    (hditInit : ∀ s, inv s → s.regs.PSTATE.DIT = 1#1)
    (hditPres : DitPreserving step inv 1#1)
    (hinImg : ∀ s, inv s → ¬ ReturnTo retPC s →
      ∃ w, lookupWord (kernelImagePairs fns) s.regs._PC = some w)
    (hwin : ∀ s, inv s → ¬ ReturnTo retPC s → inPCWindow win s) :
    CT1Spec cfg (kernelImagePairs fns) win step pub pubMem inv retPC := by
  refine ⟨hcfg, hditCfg, hct0, ?_⟩
  intro k s m obs hs hrun hnotRet
  have ⟨hmInv, hmDit⟩ := dit_preserved_runNBeforeHalt hditPres hs (hditInit s hs) hrun
  obtain ⟨w, hl⟩ := hinImg m hmInv hnotRet
  refine ⟨w, hl, hcert.lookup_noSveSme hl, ?_, ?_⟩
  · intro _
    exact ⟨hmDit, hcert.lookup_isDitWord hl⟩
  · intro hnotWin
    exact False.elim (hnotWin (hwin m hmInv hnotRet))

/-- Lift `CT0G` + `ImageBound` + `CT1KernelCert` to canonical `Grades.CT1G` (using tightened
`isDitWordV2` + `isSveSmeWordV2` unlocked by D2932): inside `win`, `PSTATE.DIT = 1` and
non-envelope words satisfy `isDitWordV2 w = true`; outside `win` (envelope prologue/epilogue),
low-equivalent operands satisfy G5. -/
theorem ct1G_of_kernelCert
    {cfg : GradeConfig} {fns : List Listing.Text} {win : PCWindow}
    {step : StepRel} {pub : List Loc} {pubMem : Nat → Prop}
    {inv : State → Prop} {retPC : BitVec 64}
    (hcfg : GradeConfig.Admissible cfg)
    (hditCfg : cfg.dit = true)
    (hct0g : CT0G step pub pubMem inv retPC)
    (himg : ImageBound (kernelImagePairs fns) pubMem inv step retPC)
    (hcert : CT1KernelCert fns)
    (hinWin : ∀ k s m obs w, inv s → RunNBeforeHalt step (ReturnTo retPC) k s m obs →
      ¬ ReturnTo retPC m → lookupWord (kernelImagePairs fns) m.regs._PC = some w →
      inPCWindow win m → ditActiveConcrete m ∧ classifyWord w ≠ some .envelope)
    (houtWin : ∀ k s₁ s₂ m₁ m₂ obs₁ obs₂ w,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunNBeforeHalt step (ReturnTo retPC) k s₁ m₁ obs₁ →
      RunNBeforeHalt step (ReturnTo retPC) k s₂ m₂ obs₂ →
      ¬ ReturnTo retPC m₁ → lookupWord (kernelImagePairs fns) m₁.regs._PC = some w →
      ¬ inPCWindow win m₁ → Agree (insnOperandLocs w) m₁.regs m₂.regs) :
    CT1G cfg (kernelImagePairs fns) win step pub pubMem inv retPC := by
  refine ⟨hcfg, hditCfg, hct0g, himg, ?_⟩
  intro k s₁ s₂ m₁ m₂ obs₁ obs₂ hs₁ hs₂ hlow hr₁ hr₂ hnotRet
  obtain ⟨w, hl, _⟩ := (himg.2 k s₁ m₁ obs₁ hs₁ hr₁).1 hnotRet
  refine ⟨w, hl, hcert.lookup_noSveSmeV2 hl, ?_, ?_⟩
  · intro hwin
    obtain ⟨hdit, hne⟩ := hinWin k s₁ m₁ obs₁ w hs₁ hr₁ hnotRet hl hwin
    exact ⟨hdit, hcert.lookup_isDitWordV2_of_nonEnvelope hl hne⟩
  · intro hnout
    exact houtWin k s₁ s₂ m₁ m₂ obs₁ obs₂ w hs₁ hs₂ hlow hr₁ hr₂ hnotRet hl
      hnout

/-- Lift `CT0V4` + `ImageBoundV3` + `CT1KernelCert` to canonical `Grades.CT1V4` (HIGH-P/HIGH-N,
`insnOperandLocsV3`, tightened `isDitWordV2` + `isSveSmeWordV2` unlocked by D2932). -/
theorem ct1V4_of_kernelCert
    {cfg : GradeConfig} {fns : List Listing.Text} {win : PCWindow}
    {step : StepRel} {pub : List Loc} {pubMem : Nat → Prop}
    {inv : State → Prop}
    (hcfg : GradeConfig.Admissible cfg)
    (hditCfg : cfg.dit = true)
    (hct0v4 : CT0V4 (kernelImagePairs fns) step pub pubMem inv)
    (himg : ImageBoundV3 (kernelImagePairs fns) pubMem inv step)
    (hcert : CT1KernelCert fns)
    (hinWin : ∀ k s m obs w, inv s → RunNBeforeHalt step (ReturnFrom s) k s m obs →
      ¬ ReturnFrom s m → lookupWord (kernelImagePairs fns) m.regs._PC = some w →
      inPCWindow win m → ditActiveConcrete m ∧ classifyWord w ≠ some .envelope)
    (houtWin : ∀ k s₁ s₂ m₁ m₂ obs₁ obs₂ w,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunNBeforeHalt step (ReturnFrom s₁) k s₁ m₁ obs₁ →
      RunNBeforeHalt step (ReturnFrom s₂) k s₂ m₂ obs₂ →
      ¬ ReturnFrom s₁ m₁ → lookupWord (kernelImagePairs fns) m₁.regs._PC = some w →
      ¬ inPCWindow win m₁ → Agree (insnOperandLocsV3 w) m₁.regs m₂.regs) :
    CT1V4 cfg (kernelImagePairs fns) win step pub pubMem inv := by
  refine ⟨hcfg, hditCfg, hct0v4, himg, ?_⟩
  intro k s₁ s₂ m₁ m₂ obs₁ obs₂ hs₁ hs₂ hlow hr₁ hr₂ hnotRet
  obtain ⟨w, hl, _⟩ := (himg.2 k s₁ m₁ obs₁ hs₁ hr₁).1 hnotRet
  refine ⟨w, hl, hcert.lookup_noSveSmeV2 hl, ?_, ?_⟩
  · intro hwin
    obtain ⟨hdit, hne⟩ := hinWin k s₁ m₁ obs₁ w hs₁ hr₁ hnotRet hl hwin
    exact ⟨hdit, hcert.lookup_isDitWordV2_of_nonEnvelope hl hne⟩
  · intro hnout
    exact houtWin k s₁ s₂ m₁ m₂ obs₁ obs₂ w hs₁ hs₂ hlow hr₁ hr₂ hnotRet hl
      hnout

/-- Lift `CT0V5` + `ImageBoundV3` + `CT1KernelCert` to strongest canonical `Grades.CT1V5`
(HIGH-Q `∀-liveness` + `CT1V4`). -/
theorem ct1V5_of_kernelCert
    {cfg : GradeConfig} {fns : List Listing.Text} {win : PCWindow}
    {step : StepRel} {pub : List Loc} {pubMem : Nat → Prop}
    {inv : State → Prop}
    (hcfg : GradeConfig.Admissible cfg)
    (hditCfg : cfg.dit = true)
    (hct0v5 : CT0V5 (kernelImagePairs fns) step pub pubMem inv)
    (himg : ImageBoundV3 (kernelImagePairs fns) pubMem inv step)
    (hcert : CT1KernelCert fns)
    (hinWin : ∀ k s m obs w, inv s → RunNBeforeHalt step (ReturnFrom s) k s m obs →
      ¬ ReturnFrom s m → lookupWord (kernelImagePairs fns) m.regs._PC = some w →
      inPCWindow win m → ditActiveConcrete m ∧ classifyWord w ≠ some .envelope)
    (houtWin : ∀ k s₁ s₂ m₁ m₂ obs₁ obs₂ w,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunNBeforeHalt step (ReturnFrom s₁) k s₁ m₁ obs₁ →
      RunNBeforeHalt step (ReturnFrom s₂) k s₂ m₂ obs₂ →
      ¬ ReturnFrom s₁ m₁ → lookupWord (kernelImagePairs fns) m₁.regs._PC = some w →
      ¬ inPCWindow win m₁ → Agree (insnOperandLocsV3 w) m₁.regs m₂.regs) :
    CT1V5 cfg (kernelImagePairs fns) win step pub pubMem inv :=
  ⟨hct0v5, ct1V4_of_kernelCert hcfg hditCfg hct0v5.1 himg hcert hinWin houtWin⟩

/-- Joint CT0 (`Region.RelContract`) + CT1 (`CT1KernelCert`) relational certificate for a
kernel region: composes `ct0-5705`'s `Region.RelContract` directly with per-function narrow DIT
certificates and `PSTATE.DIT = 1` preservation. -/
structure CT1RelCert (E : Region.Env) (fns : List Listing.Text)
    (entryPC exitPC : BitVec 64)
    (P Q : State → Prop)
    (Rel Rel' : State → State → Prop)
    (Obs : State → State → State → State → Prop) : Prop where
  relContract : Region.RelContract E entryPC exitPC P Q Rel Rel' Obs
  kernelCert : CT1KernelCert fns
  codeInKernel : ∀ p w, E.code p w → (p, w) ∈ kernelImagePairs fns
  ditEntry : ∀ s, P s → s.regs.PSTATE.DIT = 1#1
  ditExit : ∀ s, Q s → s.regs.PSTATE.DIT = 1#1

/-- Every instruction in `E.code` of a `CT1RelCert` satisfies all narrow CT1 + R3/R4 bounds. -/
theorem CT1RelCert.code_facts {E : Region.Env} {fns : List Listing.Text}
    {entryPC exitPC : BitVec 64} {P Q : State → Prop}
    {Rel Rel' : State → State → Prop} {Obs : State → State → State → State → Prop}
    (h : CT1RelCert E fns entryPC exitPC P Q Rel Rel' Obs)
    {p : BitVec 64} {w : BitVec 32} (hc : E.code p w) :
    (∃ c, classifyWord w = some c) ∧
    isSveSmeWord w = false ∧
    isSveSmeWordV2 w = false ∧
    isFpSimdWord w = false ∧
    (w &&& 0x7fe0f800#32) ≠ 0x1ac00800#32 ∧
    isDitWord w = true := by
  obtain ⟨c, hcls⟩ := h.kernelCert.mem_admissible (h.codeInKernel p w hc)
  exact ⟨⟨c, hcls⟩, classifyWord_noSveSme hcls, classifyWord_noSveSmeV2 hcls,
    classifyWord_noFpSimd hcls, classifyWord_notDiv hcls, classifyWord_isDitWord hcls⟩

/-- Pair a multi-function `CT1KernelCert` with an indexed `CT0ClaimV`. -/
theorem ct1Kernel_and_ct0V {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {L : Nat → SLab} {N : Nat} {fns : List Listing.Text}
    (hcert : CT1KernelCert fns)
    (hct0 : CT0ClaimV real inv er L N) :
    CT1KernelCert fns ∧ CT0ClaimV real inv er L N :=
  ⟨hcert, hct0⟩

/-! ## 5. Non-vacuity witness -/

/-- Non-vacuity witness: a concrete `CT1KernelCert` over a validated listing implies non-FP/SIMD
and non-SVE/SME V2 across its flattened `kernelImagePairs`. -/
theorem ct1Lift_nonvacuous :
    ∃ (fns : List Listing.Text),
      fns.length = 1 ∧
      CT1KernelCert fns ∧
      (∀ p w, lookupWord (kernelImagePairs fns) p = some w →
        isSveSmeWordV2 w = false ∧ isFpSimdWord w = false ∧ isDitWord w = true) := by
  obtain ⟨t, _, hspec, _, _, _, _, _⟩ := twoRunTable_nonvacuous
  have hcert : CT1KernelCert [t] := ct1KernelCert_singleton hspec
  refine ⟨[t], rfl, hcert, fun p w hl =>
    ⟨hcert.lookup_noSveSmeV2 hl, hcert.lookup_noFpSimd hl, hcert.lookup_isDitWord hl⟩⟩

end CertiFFI.Card.Walk.CT1Lift
end
