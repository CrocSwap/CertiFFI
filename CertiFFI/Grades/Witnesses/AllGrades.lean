/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Witnesses.LeakSteps
public import CertiFFI.Grades.Witnesses.FaultInputs
public import CertiFFI.Grades.Witnesses.TimingInputs
public import CertiFFI.Grades.Witnesses.SpecInputs
public import CertiFFI.Grades.Witnesses.ResidueInputs
public import CertiFFI.Grades.Witnesses.GradeInputs
public import CertiFFI.Grades.Witnesses.CT0
public import CertiFFI.Grades.Interface.Speculative
public import CertiFFI.Grades.Interface.Evidence

/-!
# Non-Vacuity Witnesses for All Grade Families (D1640, Deliverable 2)

Exhibits 1 passing/clean witness and 1 failing/leaky witness for EVERY grade
family (CT0Full witnesses live in `Witnesses.CT0`; zero `sorry`, zero `axiom`,
zero `ArmFull` opens):
1. **CT1**: clean DIT-window witness (`ct1_clean_witness`) and DIT=0 failure
   (`ct1_fail_dit_off`).
2. **CT2.R0–R4**: clean zero-residue witness (`ct2_r4_clean_witness`) and
   unscrubbed scratch-write failure (`ct2_r2_fail_unscrubbed`).
3. **CT-S0 / CT-S1**: SLS structural pass (`RET; SB` by `decide`) and fail
   (bare `RET`), plus CT-S1 clean & leaky `SpecModel` witnesses.
4. **CT-T / CT-P**: passing (`|t|=1.2 < 4.5`) and failing (`|t|=12.4 >= 4.5`)
   `TimingEvidence`, plus CT-P clean & leaky `PhysLeakModel` witnesses.
5. **FR0 / FR1 / FR2**: fault-free pass/fail for FR0 & FR1, and single-fault
   pass/fail under `FaultKind.skipInsn` for FR2.
-/
public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace CertiFFI.Grades.Witnesses
set_option autoImplicit false

private theorem pc_ne_add4_all (x : BitVec 64) : x ≠ x + 4#64 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  simp [BitVec.toNat_add] at h1
  omega

theorem stepAdv4_twoRun :
    TwoRunStepFull stepAdv4 [] pubAllExcept2000 (fun _ => True) := by
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ t₁ t₂ _ _ hlow hs₁ hs₂
    subst hs₁; subst hs₂
    refine ⟨?_, ?_, trivial, trivial⟩
    · unfold gradeCycleObs gradeEventDelta
      simp [hlow.1]
    · refine ⟨by simp [hlow.1], ?_, fun pa hpa => hlow.2.2 pa hpa⟩
      exact ⟨(fun l hl => by cases hl), hlow.2.1.2.1, hlow.2.1.2.2⟩
  · intro s₁ s₂ _ _ _
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

theorem stepAdv4_ct0Full (pc0 : BitVec 64) :
    CT0Full stepAdv4 [] pubAllExcept2000 (fun _ => True) (haltAt4 pc0) :=
  ct0Full_of_twoRunStepFull stepAdv4_twoRun (ct0Full_clean_haltLowDet pc0)

/-! ## 1. CT1 (Clean + DIT=0 Failure) -/

theorem sampleGradeCfg_admissible : GradeConfig.Admissible sampleGradeCfg :=
  ⟨fun _ => rfl, dummyMemCfg.admissible⟩

theorem ct1_clean_witness (pc0 : BitVec 64) :
    CT1 sampleGradeCfg stepAdv4 [] pubAllExcept2000 (fun _ => True) (haltAt4 pc0)
      (fun _ => True) (fun _ => True) (fun _ w => w = 0x91000400#32)
      (fun w => w = 0x91000400#32) (fun w => w = 0x91000400#32) (fun _ _ => True) := by
  refine ⟨rfl, stepAdv4_ct0Full pc0, fun _ _ _ _ _ _ _ w _ _ _ _ hw => ?_⟩
  exact ⟨hw, fun _ => ⟨trivial, hw⟩, fun _ => trivial⟩

theorem ct1_fail_dit_off (s₀ : State) :
    ¬ CT1 sampleGradeCfg stepAdv4 [] pubAllExcept2000 (fun _ => True)
      (haltAt4 s₀.regs._PC) (fun _ => True) (fun _ => False)
      (fun _ w => w = 0x91000400#32) (fun _ => True) (fun _ => True) (fun _ _ => True) := by
  intro hct1
  let t₀ : State := { s₀ with regs := { s₀.regs with _PC := s₀.regs._PC + 4#64 } }
  have hr : RunToHalt stepAdv4 (haltAt4 s₀.regs._PC) 1 s₀ t₀ [gradeCycleObs s₀ t₀] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) rfl (RunToHalt.done rfl)
  exact (hct1.2.2 1 0 s₀ s₀ t₀ _ [] 0x91000400#32 trivial hr (by decide)
    (RunN.zero s₀) rfl).2.1 trivial |>.1

/-! ## 2. CT2.R0–R4 (Clean Residue + Unscrubbed Memory Fail) -/

theorem ct2_r4_clean_witness (pc0 : BitVec 64) :
    CT2_R4 stepAdv4 [] pubAllExcept2000 (fun _ => True) (haltAt4 pc0)
      emptyABI [] [] [] [] False True := by
  refine ⟨⟨⟨⟨⟨stepAdv4_ct0Full pc0,
    (fun _ _ _ _ _ _ l hl => by cases hl),
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ l hl => by cases hl)⟩,
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ l hl => by cases hl)⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ hr₁ hr₂ pa hwr _ => ?_⟩,
    fun h => False.elim h⟩, Or.inl trivial⟩
  have hno : ∀ n s t obs, RunN stepAdv4 n s t obs → ¬ writtenPA obs pa := by
    intro n s t obs hr
    induction hr with
    | zero _ =>
      rintro ⟨c, hc, _⟩; cases hc
    | succ hs _ ih =>
      subst hs
      rintro ⟨c, hc, e, he, _⟩
      rcases List.mem_cons.mp hc with rfl | htl
      · unfold gradeCycleObs gradeEventDelta at he
        simp at he
      · exact ih ⟨c, htl, e, he, ‹_›⟩
  rcases hwr with h1 | h2
  · exact False.elim (hno _ _ _ _ (runToHalt_to_runN hr₁) h1)
  · exact False.elim (hno _ _ _ _ (runToHalt_to_runN hr₂) h2)

theorem ct2_r2_fail_unscrubbed (s₀ : State) :
    ¬ CT2_R2 stepWriteSecret [] (fun pa => pa ≠ 0x2000 ∧ pa ≠ 0x3000)
      (fun _ => True) (haltAt4 s₀.regs._PC) emptyABI [] [] := by
  intro hr2
  let s₁ : State := { s₀ with mem := (s₀.mem.insert 0x3000 9#8).insert 0x2000 0#8 }
  let s₂ : State := { s₀ with mem := (s₀.mem.insert 0x3000 9#8).insert 0x2000 1#8 }
  let ev₁ : Event := .memWrite 0x3000 1 (some 0x3000) (.AK_ttw ()) (some 0#8) none
  let ev₂ : Event := .memWrite 0x3000 1 (some 0x3000) (.AK_ttw ()) (some 1#8) none
  let t₁ : State := { s₁ with
      regs := { s₁.regs with _PC := s₁.regs._PC + 4#64 }
    , mem := s₁.mem.insert 0x3000 0#8
    , events := s₁.events.push ev₁ }
  let t₂ : State := { s₂ with
      regs := { s₂.regs with _PC := s₂.regs._PC + 4#64 }
    , mem := s₂.mem.insert 0x3000 1#8
    , events := s₂.events.push ev₂ }
  have hlow : LowEq (SecPolicy.ofLocs [] (fun pa => pa ≠ 0x2000 ∧ pa ≠ 0x3000)) s₁ s₂ := by
    refine ⟨rfl, ⟨(fun l hl => by cases hl), rfl, rfl⟩, fun pa ⟨h1, h2⟩ => ?_⟩
    simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm h1, Ne.symm h2]
  have hs₁ : stepWriteSecret s₁ t₁ := by simp [stepWriteSecret, s₁, t₁, ev₁]
  have hs₂ : stepWriteSecret s₂ t₂ := by simp [stepWriteSecret, s₂, t₂, ev₂]
  have hrt₁ : RunToHalt stepWriteSecret (haltAt4 s₀.regs._PC) 1 s₁ t₁
      [gradeCycleObs s₁ t₁] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) hs₁ (RunToHalt.done rfl)
  have hrt₂ : RunToHalt stepWriteSecret (haltAt4 s₀.regs._PC) 1 s₂ t₂
      [gradeCycleObs s₂ t₂] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) hs₂ (RunToHalt.done rfl)
  have hwr : writtenPA [gradeCycleObs s₁ t₁] 0x3000 := by
    refine ⟨gradeCycleObs s₁ t₁, List.mem_cons_self, gradeEraseValue ev₁, ?_,
      0x3000, 1, some 0x3000, .AK_ttw (), none, none, rfl, Nat.le_refl _, by decide⟩
    unfold gradeCycleObs gradeEventDelta
    simp [t₁, Array.toList_extract]
  have hres := hr2.2 1 1 s₁ s₂ t₁ t₂ _ _ trivial trivial hlow hrt₁ hrt₂
    0x3000 (Or.inl hwr) id
  rcases hres with heq | ⟨hrest, _⟩
  · simp [t₁, t₂] at heq
  · simp only [t₁, s₁, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] at hrest
    simp at hrest

/-! ## 3. CT-S0 (SLS Structural Check by `decide`) & CT-S1 -/

theorem ctS0_pass_sls :
    CT_S0 sampleGradeCfg [(0x1000#64, 0xd65f03c0#32), (0x1004#64, 0xd50330ff#32)] [slsCheck] := by
  intro c hc
  rcases List.mem_singleton.mp hc with rfl
  left; simp [slsCheck, checkSlsImg]

theorem ctS0_fail_sls :
    ¬ CT_S0 sampleGradeCfg [(0x1000#64, 0xd65f03c0#32)] [slsCheck] := by
  intro h
  rcases h slsCheck (List.mem_singleton_self _) with h1 | h2
  · simp [slsCheck, checkSlsImg] at h1
  · simp [slsCheck] at h2

theorem ctS1_clean_witness :
    CT_S1 ({ window := 32, specRun := fun _ (o : Nat) => o = 0 } : SpecModel Nat)
      [] pubAllExcept2000 (fun _ => True) := by
  intro _ _ _ _ _ _ _ h1 h2; rw [h1, h2]

theorem ctS1_leaky_witness (s₀ : State) :
    ¬ CT_S1 ({ window := 32, specRun := fun s o => o = s.mem.get? 0x2000 } :
        SpecModel (Option (BitVec 8))) [] pubAllExcept2000 (fun _ => True) := by
  intro h
  rcases ct0Full_clean_distinct_secrets s₀ with ⟨s₁, s₂, _, _, _, _, hlow, hne, _⟩
  exact hne (h s₁ s₂ _ _ trivial trivial hlow rfl rfl)

/-! ## 4. CT-T & CT-P Witnesses -/

theorem ctT_pass_witness : CT_T_Admissible ctTGood := by
  unfold CT_T_Admissible ctTGood; decide

theorem ctT_fail_witness : ¬ CT_T_Admissible ctTBad := by
  unfold CT_T_Admissible ctTBad; decide

theorem ctP_clean_witness :
    CT_P ({ stepLeak := fun _ _ => (0 : Nat) } : PhysLeakModel Nat)
      stepAdv4 [] pubAllExcept2000 (fun _ => True) := by
  intro _ _ _ _ _ _ _ _ _; rfl

theorem ctP_leaky_witness (s₀ : State) :
    ¬ CT_P ({ stepLeak := fun s _ => s.mem.get? 0x2000 } : PhysLeakModel (Option (BitVec 8)))
      stepAdv4 [] pubAllExcept2000 (fun _ => True) := by
  intro h
  rcases ct0Full_clean_distinct_secrets s₀ with ⟨s₁, s₂, _, _, _, _, hlow, hne, _⟩
  exact hne (h s₁ s₂ _ _ trivial trivial hlow rfl rfl)

/-! ## 5. FR0 / FR1 (Fault-Free) & FR2 (Single-Fault) Witnesses -/

theorem fr0_pass_witness (pc0 : BitVec 64) :
    FR0 stepAdv4 (fun _ => True) (haltAt4 pc0)
      (fun s t => t.regs._PC = s.regs._PC + 4#64)
      (fun s t => t.regs._PC = s.regs._PC + 4#64) :=
  fun _ _ _ _ _ _ hacc => hacc

theorem fr0_fail_witness (s₀ : State) :
    ¬ FR0 stepAdv4 (fun _ => True) (haltAt4 s₀.regs._PC)
      (fun _ _ => True) (fun _ _ => False) := by
  intro h
  let t₀ : State := { s₀ with regs := { s₀.regs with _PC := s₀.regs._PC + 4#64 } }
  have hr : RunToHalt stepAdv4 (haltAt4 s₀.regs._PC) 1 s₀ t₀ [gradeCycleObs s₀ t₀] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) rfl (RunToHalt.done rfl)
  exact h 1 s₀ t₀ _ trivial hr trivial

theorem fr1_pass_witness (pc0 : BitVec 64) :
    FR1 stepAdv4 (fun _ => True) (haltAt4 pc0)
      (fun s t => t.regs._PC = s.regs._PC + 4#64)
      (fun _ _ => True) (fun _ _ => True)
      (fun s t => t.regs._PC = s.regs._PC + 4#64) :=
  ⟨fr0_pass_witness pc0, fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩⟩

theorem fr1_fail_witness (s₀ : State) :
    ¬ FR1 stepAdv4 (fun _ => True) (haltAt4 s₀.regs._PC)
      (fun _ _ => True) (fun _ _ => False) (fun _ _ => True) (fun _ _ => True) := by
  intro h
  let t₀ : State := { s₀ with regs := { s₀.regs with _PC := s₀.regs._PC + 4#64 } }
  have hr : RunToHalt stepAdv4 (haltAt4 s₀.regs._PC) 1 s₀ t₀ [gradeCycleObs s₀ t₀] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) rfl (RunToHalt.done rfl)
  exact (h.2 1 s₀ t₀ _ trivial hr trivial).1

/-- Clean FR2 witness: if `aborted t` holds whenever PC did not reach `pc0 + 4`,
    then skipping 1 instruction aborts cleanly instead of returning a wrong output. -/
theorem fr2_pass_witness (pc0 : BitVec 64) :
    FR2 stepAdv4 fstepSkip (fun _ => True) (haltAt4 pc0)
      (fun t => t.regs._PC ≠ pc0 + 4#64) (fun t t₀ => t.regs._PC = t₀.regs._PC) := by
  intro _ _ _ t₀ t _ _ hr₀ _
  by_cases h : t.regs._PC = pc0 + 4#64
  · right; exact h.trans (runToHalt_halted hr₀).symm
  · left; exact h

/-- Failing FR2 witness: without abort on skipped check (`aborted := False`),
    a single `skipInsn` fault produces `t.regs._PC = s₀.regs._PC ≠ s₀.regs._PC + 4`. -/
theorem fr2_fail_witness (s₀ : State) :
    ¬ FR2 stepAdv4 fstepSkip (fun _ => True) (haltAt4 s₀.regs._PC)
      (fun _ => False) (fun t t₀ => t.regs._PC = t₀.regs._PC) := by
  intro hfr2
  let t₀ : State := { s₀ with regs := { s₀.regs with _PC := s₀.regs._PC + 4#64 } }
  have hr₀ : RunToHalt stepAdv4 (haltAt4 s₀.regs._PC) 1 s₀ t₀ [gradeCycleObs s₀ t₀] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) rfl (RunToHalt.done rfl)
  let sched : FaultSchedule 1 := ⟨[⟨0, .skipInsn⟩], Nat.le_refl 1⟩
  have hfr : FaultedRun stepAdv4 fstepSkip sched.events 1 s₀ s₀ :=
    FaultedRun.fault rfl (FaultedRun.zero [] s₀)
  rcases hfr2 sched 1 s₀ t₀ s₀ _ trivial hr₀ hfr with hab | heq
  · exact hab
  · exact pc_ne_add4_all s₀.regs._PC heq


/-! ## 6. Canonical Pinned-Spec Witnesses & PlantGr3 Refutations (LOW-3) -/

/-- **PlantGr3 P10 / MED-1 refutation**: `stepLeaky` fails `CT0Return` for
    EVERY `retPC : BitVec 64` (whether `s₀.regs._PC = retPC` or not). -/
theorem ct0Return_leaky_fails_all_retPC (s₀ : State) (retPC : BitVec 64) :
    ¬ CT0Return stepLeaky [] pubAllExcept2000 (fun _ => True) retPC := by
  intro hct
  by_cases hret : s₀.regs._PC = retPC
  · exact hct.1 s₀ trivial hret
  · let s₁ : State := { s₀ with mem := s₀.mem.insert 0x2000 0#8 }
    let s₂ : State := { s₀ with mem := s₀.mem.insert 0x2000 1#8 }
    let t₁ : State := { s₁ with regs := { s₁.regs with _PC := s₁.regs._PC + 4#64 } }
    let t₂ : State := { s₂ with regs := { s₂.regs with _PC := s₂.regs._PC + 8#64 } }
    have hlow : LowEq ct0TestPolicy s₁ s₂ := by
      refine ⟨rfl, ⟨(fun l hl => by cases hl), rfl, rfl⟩, fun pa hpa => ?_⟩
      simp only [ct0TestPolicy, SecPolicy.ofLocs, pubAllExcept2000] at hpa
      simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm hpa]
    have hr₁ : RunNBeforeHalt stepLeaky (ReturnTo retPC) 1 s₁ t₁ [gradeCycleObs s₁ t₁] :=
      RunNBeforeHalt.succ hret (by simp [stepLeaky, s₁, t₁]) (RunNBeforeHalt.zero t₁)
    have hr₂ : RunNBeforeHalt stepLeaky (ReturnTo retPC) 1 s₂ t₂ [gradeCycleObs s₂ t₂] :=
      RunNBeforeHalt.succ hret (by simp [stepLeaky, s₂, t₂]) (RunNBeforeHalt.zero t₂)
    have hpc := (hct.2.2.2 1 s₁ s₂ t₁ t₂ _ _ trivial trivial hlow hr₁ hr₂).2.1
    have h1 := congrArg BitVec.toNat hpc
    simp [t₁, t₂, s₁, s₂, BitVec.toNat_add] at h1
    omega

/-- **PlantGr3 P5 refutation**: `stepLeaky` fails `CT2_R4_Spec` for EVERY
    `img`, `retPC`, and `pol`. -/
theorem ct2_r4_spec_refutes_P5_leaky (s₀ : State)
    (img : List (BitVec 64 × BitVec 32)) (retPC : BitVec 64) (pol : ResiduePolicy) :
    ¬ CT2_R4_Spec img stepLeaky [] pubAllExcept2000 (fun _ => True) retPC pol :=
  fun h => ct0Return_leaky_fails_all_retPC s₀ retPC (ct2_r4_spec_implies_r0 h).1

/-- **PlantGr3 P6 refutation**: `stepLeaky` fails `CT1Spec` for EVERY `cfg`,
    `img`, `win`, and `retPC`. -/
theorem ct1Spec_refutes_P6_leaky (s₀ : State) (cfg : GradeConfig)
    (img : List (BitVec 64 × BitVec 32)) (win : PCWindow) (retPC : BitVec 64) :
    ¬ CT1Spec cfg img win stepLeaky [] pubAllExcept2000 (fun _ => True) retPC :=
  fun h => ct0Return_leaky_fails_all_retPC s₀ retPC (ct1Spec_implies_ct0Return h)

/-- **PlantGr3 P6b refutation (DIT=0)**: a state with `PSTATE.DIT = 0#1`
    inside `win` fails `CT1Spec` even on clean `stepAdv4`. -/
theorem ct1Spec_refutes_P6b_dit_off (s₀ : State) (cfg : GradeConfig)
    (img : List (BitVec 64 × BitVec 32)) :
    let s : State := { s₀ with regs := { s₀.regs with
        _PC := 0x1000#64, PSTATE := { s₀.regs.PSTATE with DIT := 0#1 } } }
    ¬ CT1Spec cfg img (0x1000#64, 0x1008#64) stepAdv4 [] pubAllExcept2000
        (fun x => x = s) 0x1004#64 := by
  intro s hct1
  have hnh : ¬ ReturnTo 0x1004#64 s := by
    simp [ReturnTo, s]
  rcases hct1.2.2.2 0 s s [] rfl (RunNBeforeHalt.zero s) hnh with
    ⟨_, _, _, hwin, _⟩
  have hin : inPCWindow (0x1000#64, 0x1008#64) s := by
    simp [inPCWindow, s]
  have hdit := (hwin hin).1
  simp [ditActiveConcrete, s] at hdit

/-- **PlantGr3 P6b refutation (UDIV in DIT window)**: `UDIV x0, x1, x2`
    (`0x9ac20820#32`) at `0x1000` fails `CT1Spec` even with `PSTATE.DIT = 1#1`. -/
theorem ct1Spec_refutes_P6b_udiv (s₀ : State) (cfg : GradeConfig) :
    let s : State := { s₀ with regs := { s₀.regs with
        _PC := 0x1000#64, PSTATE := { s₀.regs.PSTATE with DIT := 1#1 } } }
    ¬ CT1Spec cfg [(0x1000#64, 0x9ac20820#32)] (0x1000#64, 0x1008#64)
        stepAdv4 [] pubAllExcept2000 (fun x => x = s) 0x1004#64 := by
  intro s hct1
  have hnh : ¬ ReturnTo 0x1004#64 s := by
    simp [ReturnTo, s]
  rcases hct1.2.2.2 0 s s [] rfl (RunNBeforeHalt.zero s) hnh with
    ⟨w, hlu, _, hwin, _⟩
  have hw : w = 0x9ac20820#32 := by
    simp [lookupWord, s] at hlu
    exact hlu.symm
  subst hw
  have hin : inPCWindow (0x1000#64, 0x1008#64) s := by
    simp [inPCWindow, s]
  have hdit := (hwin hin).2
  simp [isDitWord, isSveSmeWord, inDitGroup, ditGroups] at hdit

/-- **PlantGr3 P6b refutation (SDIV in DIT window)**: `SDIV x0, x1, x2`
    (`0x9ac20c20#32`) at `0x1000` fails `CT1Spec` even with `PSTATE.DIT = 1#1`. -/
theorem ct1Spec_refutes_P6b_sdiv (s₀ : State) (cfg : GradeConfig) :
    let s : State := { s₀ with regs := { s₀.regs with
        _PC := 0x1000#64, PSTATE := { s₀.regs.PSTATE with DIT := 1#1 } } }
    ¬ CT1Spec cfg [(0x1000#64, 0x9ac20c20#32)] (0x1000#64, 0x1008#64)
        stepAdv4 [] pubAllExcept2000 (fun x => x = s) 0x1004#64 := by
  intro s hct1
  have hnh : ¬ ReturnTo 0x1004#64 s := by
    simp [ReturnTo, s]
  rcases hct1.2.2.2 0 s s [] rfl (RunNBeforeHalt.zero s) hnh with
    ⟨w, hlu, _, hwin, _⟩
  have hw : w = 0x9ac20c20#32 := by
    simp [lookupWord, s] at hlu
    exact hlu.symm
  subst hw
  have hin : inPCWindow (0x1000#64, 0x1008#64) s := by
    simp [inPCWindow, s]
  have hdit := (hwin hin).2
  simp [isDitWord, isSveSmeWord, inDitGroup, ditGroups] at hdit

/-- Both word classifiers reject `UDIV` and `SDIV`, 32 and 64 bits. -/
theorem isDitWord_rejects_divisions :
    [0x1ac20820#32,   -- UDIV W0, W1, W2
     0x9ac20820#32,   -- UDIV X0, X1, X2
     0x1ac20c20#32,   -- SDIV W0, W1, W2
     0x9ac20c20#32    -- SDIV X0, X1, X2
    ].all (fun w => !isDitWord w && !isDitWordV2 w) = true := by
  decide +kernel

/-- Data processing that is not on Arm's list of data-independent-time instructions is
rejected by both classifiers. -/
theorem isDitWord_rejects_unlisted_data :
    [0x9ac23020#32,   -- PACGA X0, X1, X2
     0x9ac20020#32,   -- SUBP X0, X1, X2
     0xbac20020#32,   -- SUBPS X0, X1, X2
     0x9ac21020#32,   -- IRG X0, X1, X2
     0x9ac21420#32,   -- GMI X0, X1, X2
     0x91810420#32,   -- ADDG X0, X1, #16, #1
     0xd1810420#32,   -- SUBG X0, X1, #16, #1
     0x9a022020#32,   -- ADDPT X0, X1, X2
     0xda022020#32,   -- SUBPT X0, X1, X2
     0x9b620c20#32,   -- MADDPT X0, X1, X2, X3
     0x9b628c20#32,   -- MSUBPT X0, X1, X2, X3
     0xf380001f#32    -- AUTIASPPC
    ].all (fun w => !isDitWord w && !isDitWordV2 w) = true := by
  decide +kernel

/-- System instructions that Arm does not list are rejected by both classifiers. -/
theorem isDitWord_rejects_system :
    [0xd500405f#32,   -- AXFLAG
     0xd500403f#32,   -- XAFLAG
     0xd53bd040#32,   -- MRS X0, TPIDR_EL0
     0xd51bd040#32,   -- MSR TPIDR_EL0, X0
     0xd53b4200#32,   -- MRS X0, NZCV
     0xd51b4200#32,   -- MSR NZCV, X0
     0xd503205f#32,   -- WFE
     0xd503233f#32,   -- PACIASP
     0xd50323bf#32,   -- AUTIASP
     0xd5033fdf#32,   -- ISB
     0xd50b7420#32,   -- DC ZVA, X0
     0xd5700000#32,   -- MRRS
     0xd5500000#32,   -- MSRR
     0xd5480000#32    -- SYSP
    ].all (fun w => !isDitWord w && !isDitWordV2 w) = true := by
  decide +kernel

/-- The few system instructions that both classifiers accept. -/
theorem isDitWord_accepts_system :
    [0xd503201f#32,   -- NOP
     0xd50330ff#32,   -- SB
     0xd503229f#32,   -- CSDB
     0xd503405f#32,   -- MSR DIT, #0
     0xd503415f#32    -- MSR DIT, #1
    ].all (fun w => isDitWord w && isDitWordV2 w) = true := by
  decide +kernel

/-- `CFINV` and the other accesses to `DIT` and `SSBS`: accepted by `isDitWord` only. -/
theorem isDitWord_accepts_envelope :
    [0xd500401f#32,   -- CFINV
     0xd53b42a0#32,   -- MRS X0, DIT
     0xd51b42a0#32,   -- MSR DIT, X0
     0xd53b42c0#32,   -- MRS X0, SSBS
     0xd51b42c0#32,   -- MSR SSBS, X0
     0xd503403f#32,   -- MSR SSBS, #0
     0xd503413f#32    -- MSR SSBS, #1
    ].all (fun w => isDitWord w && !isDitWordV2 w) = true := by
  decide +kernel

/-- Listed data processing that the table of generated proofs does not contain stays accepted. -/
theorem isDitWord_accepts_listed_data :
    [0x9ac22820#32,   -- ASRV X0, X1, X2
     0x9ac24c20#32,   -- CRC32X W0, W1, X2
     0x9ac26020#32,   -- SMAX X0, X1, X2
     0x91c00420#32,   -- SMAX X0, X1, #1
     0x9b028c20#32,   -- MSUB X0, X1, X2, X3
     0x9b427c20#32,   -- SMULH X0, X1, X2
     0xfa420020#32,   -- CCMP X1, X2, #0, EQ
     0xdac02020#32,   -- ABS X0, X1
     0xba000420#32,   -- RMIF X1, #0, #0
     0x3a00082d#32    -- SETF8 W1
    ].all (fun w => isDitWord w && isDitWordV2 w) = true := by
  decide +kernel

/-- `CAS`, `CASP` and `SWP` in all sizes and orderings are rejected by both classifiers. -/
theorem isDitWord_rejects_swaps :
    [0xc8a07c41#32,   -- CAS X0, X1, [X2]
     0x88a07c41#32,   -- CAS W0, W1, [X2]
     0xc8e07c41#32,   -- CASA X0, X1, [X2]
     0x88e07c41#32,   -- CASA W0, W1, [X2]
     0xc8a0fc41#32,   -- CASL X0, X1, [X2]
     0x88a0fc41#32,   -- CASL W0, W1, [X2]
     0xc8e0fc41#32,   -- CASAL X0, X1, [X2]
     0x88e0fc41#32,   -- CASAL W0, W1, [X2]
     0x08a07c41#32,   -- CASB W0, W1, [X2]
     0x08e07c41#32,   -- CASAB W0, W1, [X2]
     0x08a0fc41#32,   -- CASLB W0, W1, [X2]
     0x08e0fc41#32,   -- CASALB W0, W1, [X2]
     0x48a07c41#32,   -- CASH W0, W1, [X2]
     0x48e07c41#32,   -- CASAH W0, W1, [X2]
     0x48a0fc41#32,   -- CASLH W0, W1, [X2]
     0x48e0fc41#32,   -- CASALH W0, W1, [X2]
     0x48207c82#32,   -- CASP X0, X1, X2, X3, [X4]
     0x08207c82#32,   -- CASP W0, W1, W2, W3, [X4]
     0x48607c82#32,   -- CASPA X0, X1, X2, X3, [X4]
     0x08607c82#32,   -- CASPA W0, W1, W2, W3, [X4]
     0x4820fc82#32,   -- CASPL X0, X1, X2, X3, [X4]
     0x0820fc82#32,   -- CASPL W0, W1, W2, W3, [X4]
     0x4860fc82#32,   -- CASPAL X0, X1, X2, X3, [X4]
     0x0860fc82#32,   -- CASPAL W0, W1, W2, W3, [X4]
     0xf8208041#32,   -- SWP X0, X1, [X2]
     0xb8208041#32,   -- SWP W0, W1, [X2]
     0xf8a08041#32,   -- SWPA X0, X1, [X2]
     0xb8a08041#32,   -- SWPA W0, W1, [X2]
     0xf8608041#32,   -- SWPL X0, X1, [X2]
     0xb8608041#32,   -- SWPL W0, W1, [X2]
     0xf8e08041#32,   -- SWPAL X0, X1, [X2]
     0xb8e08041#32,   -- SWPAL W0, W1, [X2]
     0x38208041#32,   -- SWPB W0, W1, [X2]
     0x38a08041#32,   -- SWPAB W0, W1, [X2]
     0x38608041#32,   -- SWPLB W0, W1, [X2]
     0x38e08041#32,   -- SWPALB W0, W1, [X2]
     0x78208041#32,   -- SWPH W0, W1, [X2]
     0x78a08041#32,   -- SWPAH W0, W1, [X2]
     0x78608041#32,   -- SWPLH W0, W1, [X2]
     0x78e08041#32    -- SWPALH W0, W1, [X2]
    ].all (fun w => !isDitWord w && !isDitWordV2 w) = true := by
  decide +kernel

/-- The unprivileged `CAST`, `CASPT` and `SWPT` in all sizes and orderings are rejected by both
classifiers. -/
theorem isDitWord_rejects_unprivileged_swaps :
    [0xc9807c41#32,   -- CAST X0, X1, [X2]
     0xc9c07c41#32,   -- CASAT X0, X1, [X2]
     0xc980fc41#32,   -- CASLT X0, X1, [X2]
     0xc9c0fc41#32,   -- CASALT X0, X1, [X2]
     0x49807c82#32,   -- CASPT X0, X1, X2, X3, [X4]
     0x49c07c82#32,   -- CASPAT X0, X1, X2, X3, [X4]
     0x4980fc82#32,   -- CASPLT X0, X1, X2, X3, [X4]
     0x49c0fc82#32,   -- CASPALT X0, X1, X2, X3, [X4]
     0x59208441#32,   -- SWPT X0, X1, [X2]
     0x19208441#32,   -- SWPT W0, W1, [X2]
     0x59a08441#32,   -- SWPTA X0, X1, [X2]
     0x19a08441#32,   -- SWPTA W0, W1, [X2]
     0x59608441#32,   -- SWPTL X0, X1, [X2]
     0x19608441#32,   -- SWPTL W0, W1, [X2]
     0x59e08441#32,   -- SWPTAL X0, X1, [X2]
     0x19e08441#32    -- SWPTAL W0, W1, [X2]
    ].all (fun w => !isDitWord w && !isDitWordV2 w) = true := by
  decide +kernel

/-- The other loads, stores and atomic operations stay accepted. -/
theorem isDitWord_accepts_memory :
    [0xf9400020#32,   -- LDR X0, [X1]
     0xf8626820#32,   -- LDR X0, [X1, X2]
     0xf9000020#32,   -- STR X0, [X1]
     0xf8226820#32,   -- STR X0, [X1, X2]
     0xa9400440#32,   -- LDP X0, X1, [X2]
     0xa9000440#32,   -- STP X0, X1, [X2]
     0xc8dffc20#32,   -- LDAR X0, [X1]
     0xc89ffc20#32,   -- STLR X0, [X1]
     0xc85f7c20#32,   -- LDXR X0, [X1]
     0xc8007c41#32,   -- STXR W0, X1, [X2]
     0xc87f0440#32,   -- LDXP X0, X1, [X2]
     0xc8200861#32,   -- STXP W0, X1, X2, [X3]
     0xf8200041#32,   -- LDADD X0, X1, [X2]
     0xf8e00041#32,   -- LDADDAL X0, X1, [X2]
     0x38201041#32,   -- LDCLRB W0, W1, [X2]
     0xb8207041#32,   -- LDUMIN W0, W1, [X2]
     0xf8bfc020#32,   -- LDAPR X0, [X1]
     0x59200441#32,   -- LDTADD X0, X1, [X2]
     0x19e00441#32,   -- LDTADDAL W0, W1, [X2]
     0xc95f7c20#32,   -- LDTXR X0, [X1]
     0xc9007c41#32,   -- STTXR W0, X1, [X2]
     0x19218040#32    -- SWPP X0, X1, [X2]
    ].all (fun w => isDitWord w && isDitWordV2 w) = true := by
  decide +kernel

/-- **Canonical CT-S0 pass witness**: `RET; SB` under `sampleGradeCfg`
    discharges ALL 4 `SpecVariant`s (`spectreV1`, `spectreV2`, `ssb`, `sls`). -/
theorem ctS0Spec_pass_clean :
    CT_S0_Spec sampleGradeCfg [(0x1000#64, 0xd65f03c0#32), (0x1004#64, 0xd50330ff#32)] := by
  refine ⟨sampleGradeCfg_admissible, fun v => ?_⟩
  cases v
  · left; simp [pinnedSpecCheck, checkSpectreV1Pinned]
  · right; rfl
  · right; rfl
  · left; simp [pinnedSpecCheck, checkSlsPinned]

/-- **PlantGr3 P7 refutation (bare RET)**: fails `CT_S0_Spec` for EVERY
    `cfg : GradeConfig` (empty check list is unexpressible). -/
theorem ctS0Spec_refutes_P7_bare_ret (cfg : GradeConfig) :
    ¬ CT_S0_Spec cfg [(0x1000#64, 0xd65f03c0#32)] := by
  intro h
  rcases h.2 .sls with h1 | h2
  · simp [pinnedSpecCheck, checkSlsPinned] at h1
  · simp [hwSpecBacked] at h2

/-- **MED-3 / CT-S0 hardware backing refutation**: `csv2 = false` fails
    `CT_S0_Spec` for EVERY `img`. -/
theorem ctS0Spec_refutes_no_csv2 (cfg : GradeConfig) (hno : cfg.csv2 = false)
    (img : CodeImage) : ¬ CT_S0_Spec cfg img := by
  intro h
  rcases h.2 .v2_bhb with h1 | h2
  · simp [pinnedSpecCheck] at h1
  · simp [hwSpecBacked, hno] at h2

/-- **PlantGr3 P9 refutation**: `outputCheckAccepted := False` makes `FR0_Spec`
    FALSE (not vacuous!) whenever a return run exists. -/
theorem fr0Spec_refutes_P9_false_accept (s₀ : State) (abortPC : BitVec 64)
    (spec : State → State → Prop) :
    ¬ FR0_Spec stepAdv4 (fun _ => True) (s₀.regs._PC + 4#64) abortPC
        (fun _ _ => True) (fun _ _ => False) spec := by
  intro hfr0
  let t₀ : State := { s₀ with regs := { s₀.regs with _PC := s₀.regs._PC + 4#64 } }
  have hr : RunToHalt stepAdv4 (ReturnTo (s₀.regs._PC + 4#64)) 1 s₀ t₀
      [gradeCycleObs s₀ t₀] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) rfl (RunToHalt.done rfl)
  exact (hfr0.2 1 s₀ t₀ _ trivial hr).2.1

/-- **Canonical FR2_Spec pass witness** (empty `outLocs`, `abortPC ≠ retPC`):
    `stepAdv4` reaches `retPC` on any 1-fault schedule. -/
theorem fr2Spec_pass_clean (pc0 : BitVec 64) :
    FR2_Spec stepAdv4 (fun s => s.regs._PC = pc0) (pc0 + 4#64) (pc0 + 8#64) [] := by
  refine ⟨by
      intro h; have h1 := congrArg BitVec.toNat h
      simp [BitVec.toNat_add] at h1; omega,
    fun sched n s t₀ t obs hs hr₀ hfr => ?_⟩
  right
  refine ⟨?_, fun l hl => by cases hl⟩
  rcases sched with ⟨evs, _⟩
  cases hr₀ with
  | done hh =>
    exact False.elim (pc_ne_add4_all pc0 (hs.symm.trans hh))
  | step _ hstep hr₁ =>
    cases hstep
    cases hr₁ with
    | done _ =>
      cases hfr with
      | normal hs' hr' =>
        cases hs'; cases hr'
        simp [ReturnTo, hs]
      | @fault ev _ _ _ _ _ _ _ hf hr' =>
        cases hr'
        cases ev with
        | mk _ k =>
          cases k with
          | skipInsn => cases hf; simp [ReturnTo, hs]
          | regBitFlip _ _ => cases hf; simp [ReturnTo, hs]
          | flagFlip _ => cases hf; simp [ReturnTo, hs]
          | memBitFlip _ _ => cases hf; simp [ReturnTo, hs]
          | branchInvert => cases hf; simp [ReturnTo, hs]
    | step hnh _ _ => exact False.elim (hnh (by simp [ReturnTo, hs]))

/-- **PlantGr3 P8 refutation**: `aborted := True` is unexpressible in `FR2_Spec`,
    and a single `FaultKind.corruptReg` on `x0` at cycle 0 refutes `FR2_Spec`
    with `outLocs := [.gpr ⟨0, _⟩]` for EVERY `abortPC ≠ pc0 + 4`. -/
theorem fr2Spec_refutes_P8_corrupt (s₀ : State) (abortPC : BitVec 64) :
    ¬ FR2_Spec stepAdv4 (fun s => s.regs._PC = s₀.regs._PC)
        (s₀.regs._PC + 4#64) abortPC [.gpr ⟨0, by decide⟩] := by
  intro ⟨hne, hfr2⟩
  let t₀ : State := { s₀ with regs := { s₀.regs with _PC := s₀.regs._PC + 4#64 } }
  let badVal : BitVec 64 := s₀.regs.gpr[0] ^^^ (1#64 <<< 0)
  let t : State := { s₀ with regs := { s₀.regs with
      _PC := s₀.regs._PC + 4#64
    , gpr := s₀.regs.gpr.set 0 badVal } }
  have hr₀ : RunToHalt stepAdv4 (ReturnTo (s₀.regs._PC + 4#64)) 1 s₀ t₀
      [gradeCycleObs s₀ t₀] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) rfl (RunToHalt.done rfl)
  let sched : FaultSchedule 1 := ⟨[⟨0, .regBitFlip ⟨0, by decide⟩ ⟨0, by decide⟩⟩], Nat.le_refl 1⟩
  have hf : faultKindStep (.regBitFlip ⟨0, by decide⟩ ⟨0, by decide⟩) s₀ t := rfl
  have hfr : FaultedRunAt stepAdv4 sched.events 0 1 s₀ t :=
    FaultedRunAt.fault rfl hf (FaultedRunAt.zero 1 t)
  rcases hfr2 sched 1 s₀ t₀ t _ rfl hr₀ hfr with hab | ⟨_, hag⟩
  · exact hne hab
  · have h0 := hag (.gpr ⟨0, by decide⟩) (List.mem_singleton_self _)
    have hgpr := congrArg (fun r => r.gpr[0]) h0
    simp [Loc.copy, t, t₀, badVal] at hgpr
    have hbit := congrArg (fun x : BitVec 64 => x.getLsbD 0) hgpr
    simp at hbit


/-! ## 7. PlantGr4 Refutations (HIGH-E..J, MED-5..7) -/

/-- **PlantGr4 P11 refutation (`inv := False`)**: `CT0G` is FALSE for `inv := False`
    for ANY `step`, `pub`, `pubMem`, `retPC`. -/
theorem ct0G_refutes_P11_invFalse (step : StepRel) (pub : List Loc)
    (pubMem : Nat → Prop) (retPC : BitVec 64) :
    ¬ CT0G step pub pubMem (fun _ => False) retPC := by
  intro h
  rcases h.1.1 with ⟨_, _, h1, _⟩
  exact h1

/-- **PlantGr4 P11 refutation (singleton secret `inv`)**: an invariant
    collapsing the secret byte at `0x2000` to `0#8` fails `InvAdmissible`
    (cannot be closed under `LowEq`). -/
theorem ct0G_refutes_P11_singletonSecret (s₀ : State) (step : StepRel)
    (retPC : BitVec 64) :
    ¬ CT0G step [] pubAllExcept2000 (fun s => s.mem.get? 0x2000 = some 0#8) retPC := by
  intro h
  let s₁ : State := { s₀ with mem := s₀.mem.insert 0x2000 0#8 }
  let s₂ : State := { s₀ with mem := s₀.mem.insert 0x2000 1#8 }
  have hlow : LowEq ct0TestPolicy s₁ s₂ := by
    refine ⟨rfl, ⟨(fun l hl => by cases hl), rfl, rfl⟩, fun pa hpa => ?_⟩
    simp only [ct0TestPolicy, SecPolicy.ofLocs, pubAllExcept2000] at hpa
    simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm hpa]
  have h2 : s₂.mem.get? 0x2000 = some 0#8 := h.1.2 s₁ s₂ (by simp [s₁]) hlow
  simp [s₂] at h2

/-- **PlantGr4 P12 refutation (`img := []`)**: empty `img` fails `ImageBound`
    (and thus `CT2_R3_G` / `CT1G`) on any non-halted valid state. -/
theorem ct2_r3_g_refutes_P12_emptyImg (step : StepRel) (pub : List Loc)
    (pubMem : Nat → Prop) (inv : State → Prop) (retPC : BitVec 64)
    (pol : ResiduePolicy) (regs : List MemRegion) :
    ¬ CT2_R3_G [] step pub pubMem inv retPC pol regs := by
  intro h
  have hct0g := h.1.1.1.1
  have himg := h.1.1.1.2.1
  rcases hct0g.1.1 with ⟨s₁, _, hi₁, _⟩
  have hnh : ¬ ReturnTo retPC s₁ := hct0g.2.1 s₁ hi₁
  rcases (himg.2 0 s₁ s₁ [] hi₁ (RunNBeforeHalt.zero s₁)).1 hnh with ⟨_, hlu, _⟩
  simp [lookupWord] at hlu

/-- **PlantGr4 P13 refutation**: `FR0_G` has no free `outputCheckRan` Prop;
    `stepAdv4` (which never visits `checkPC ≠ pc0`) fails `FR0_G`. -/
theorem fr0G_refutes_P13_missingCheck (s₀ : State) :
    ¬ FR0_G stepAdv4 (fun s => s.regs._PC = 0x1000#64)
        0x2000#64 0x1004#64 0x1008#64 (fun _ _ => True) := by
  intro hfr0
  let s : State := { s₀ with regs := { s₀.regs with _PC := 0x1000#64 } }
  let t : State := { s with regs := { s.regs with _PC := 0x1004#64 } }
  have hr : RunToHalt stepAdv4 (ReturnTo 0x1004#64) 1 s t [gradeCycleObs s t] :=
    RunToHalt.step (by simp [ReturnTo, s]) (by simp [stepAdv4, s, t]) (RunToHalt.done rfl)
  rcases (hfr0.2.2.2.2.1 1 s t _ rfl hr).1 with ⟨c, hc, hpc⟩
  rcases List.mem_singleton.mp hc with rfl
  simp [gradeCycleObs, s] at hpc

/-- **PlantGr4 P14 refutation (unguarded `BR x0`)**: `branchRegisterBase 0#4` without
    `SB` at `a + 4` fails `CT_S0_G` for EVERY `cfg`, `entryPC`, `inv`. -/
theorem ctS0G_refutes_P14_unguarded_br (cfg : GradeConfig) (entryPC : BitVec 64)
    (inv : State → Prop) :
    ¬ CT_S0_G cfg [(0x1000#64, branchRegisterBase 0#4)] entryPC inv := by
  intro h
  have hsls := h.2.2.2.1
  simp [checkSlsAtAddr, isSlsTransfer, branchRegisterBase,
    branchRegisterMask, lookupWord] at hsls

/-- **PlantGr4 P14 refutation (unguarded `CBZ x0, +8`)**: `0xb4000040#32`
    without `SB` at `a + 4` and target fails `CT_S0_G` for EVERY `cfg`. -/
theorem ctS0G_refutes_P14_unguarded_cbz (cfg : GradeConfig) (entryPC : BitVec 64)
    (inv : State → Prop) :
    ¬ CT_S0_G cfg [(0x1000#64, 0xb4000040#32)] entryPC inv := by
  intro h
  have hv1 := h.2.2.2.2.1
  simp [checkSpectreV1AtAddr, condBranchTarget, lookupWord] at hv1

/-- **HIGH-J refutation (SSBS=1 at runtime)**: even with `cfg.ssbs = true`,
    a valid state with `PSTATE.SSBS = 1#1` fails `CT_S0_G`. -/
theorem ctS0G_refutes_P14_ssbs_on (s₀ : State) (cfg : GradeConfig)
    (img : CodeImage) (entryPC : BitVec 64) :
    let s : State := { s₀ with regs := { s₀.regs with
        PSTATE := { s₀.regs.PSTATE with SSBS := 1#1 } } }
    ¬ CT_S0_G cfg img entryPC (fun x => x = s) := by
  intro s h
  have hssbs := h.2.2.2.2.2.2.2 s rfl
  simp [s] at hssbs

/-- **Self-attack refutation**: `CT_S0_G` rejects `img := []` and `inv := False`. -/
theorem ctS0G_refutes_emptyImg (cfg : GradeConfig) (entryPC : BitVec 64)
    (inv : State → Prop) : ¬ CT_S0_G cfg [] entryPC inv :=
  fun h => h.2.1 rfl

theorem ctS0G_refutes_invFalse (cfg : GradeConfig) (img : CodeImage)
    (entryPC : BitVec 64) : ¬ CT_S0_G cfg img entryPC (fun _ => False) := by
  intro h; rcases h.2.2.1 with ⟨_, hf⟩; exact hf

/-- **PlantGr4 P15 refutation (SME FMOPA `0x80800000`)**: `isSveSmeWordV2`
    classifies SME data-processing `0x80800000#32` as `true`. -/
theorem isSveSmeWordV2_catches_P15_fmopa :
    isSveSmeWordV2 0x80800000#32 = true := by
  simp [isSveSmeWordV2]

/-- **MED-5 refutation**: `declSecretOutRegs := allGprLocs` violates
    `ResiduePolicy.WellFormed` (e.g. `x19` is not in `abiReturnRegLocs`). -/
theorem residuePolicy_refutes_allGpr_declSecret (regs : List MemRegion) :
    ¬ ResiduePolicy.WellFormed
        { pubArgRegs := [], unchangedOutRegs := []
        , declSecretOutRegs := allGprLocs, declSecretOutMem := fun _ => False }
        regs := by
  intro h
  have h19 : Loc.gpr ⟨19, by decide⟩ ∈ allGprLocs := by
    simp [allGprLocs]
  have hin := h.1 (Loc.gpr ⟨19, by decide⟩) h19
  simp [abiReturnRegLocs] at hin; omega

/-- **HIGH-H refutation**: empty outputs (`outLocs := []`, `outMem := []`)
    violate `FR2_G`. -/
theorem fr2G_refutes_empty_outputs (step : StepRel) (inv : State → Prop)
    (retPC abortPC : BitVec 64) :
    ¬ FR2_G step inv retPC abortPC [] [] := by
  intro h
  rcases h.2.2.1 with h1 | h2
  · exact h1 rfl
  · exact h2 rfl


/-- **Self-attack refutation**: `pubMem := True` (empty secret set) fails `CT0G`. -/
theorem ct0G_refutes_pubMemTrue (step : StepRel) (pub : List Loc)
    (inv : State → Prop) (retPC : BitVec 64) :
    ¬ CT0G step pub (fun _ => True) inv retPC := by
  intro h
  rcases h.1.1 with ⟨_, _, _, _, _, pa, hnp, _⟩
  exact hnp trivial

/-- **Self-attack refutation**: `step := False` (unreachable return) fails
    `FR0_G` and `FR2_G` for ANY `inv`, `checkPC`, `retPC`, `abortPC`. -/
theorem fr0G_refutes_stepFalse (inv : State → Prop)
    (checkPC retPC abortPC : BitVec 64) (spec : State → State → Prop)
    (hstart : ∀ s, inv s → ¬ ReturnTo retPC s) :
    ¬ FR0_G (fun _ _ => False) inv checkPC retPC abortPC spec := by
  intro h
  rcases h.1 with ⟨n, s, t, obs, hi, hr⟩
  cases hr with
  | done hh => exact hstart s hi hh
  | step _ hs _ => exact hs

theorem fr2G_refutes_stepFalse (inv : State → Prop) (retPC abortPC : BitVec 64)
    (outLocs : List Loc) (outMem : List MemRegion)
    (hstart : ∀ s, inv s → ¬ ReturnTo retPC s) :
    ¬ FR2_G (fun _ _ => False) inv retPC abortPC outLocs outMem := by
  intro h
  rcases h.1 with ⟨n, s, t, obs, hi, hr⟩
  cases hr with
  | done hh => exact hstart s hi hh
  | step _ hs _ => exact hs

/-- **Self-attack refutation**: `declSecretOutMem := True` violates
    `ResiduePolicy.WellFormed` for ANY finite `outRegions : List MemRegion`. -/
theorem residuePolicy_refutes_declSecretMemTrue (outRegions : List MemRegion) :
    ¬ ResiduePolicy.WellFormed
        { pubArgRegs := [], unchangedOutRegs := []
        , declSecretOutRegs := [], declSecretOutMem := fun _ => True }
        outRegions := by
  intro h
  let bound : Nat := outRegions.foldl (fun acc r => acc + r.base + r.size) 0 + 1
  have hin : inMemRegions outRegions bound := (h.2.2 bound).mp trivial
  rcases hin with ⟨r, hr, _, hlt⟩
  have hle : ∀ (rs : List MemRegion) (acc : Nat),
      r ∈ rs → r.base + r.size ≤ rs.foldl (fun a x => a + x.base + x.size) acc := by
    intro rs
    induction rs with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro acc hm
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | htl
      · have hmono : ∀ (ys : List MemRegion) (a : Nat),
            a ≤ ys.foldl (fun b y => b + y.base + y.size) a := by
          intro ys
          induction ys with
          | nil => intro a; exact Nat.le_refl a
          | cons y ys' ihy =>
            intro a; simp only [List.foldl_cons]
            exact Nat.le_trans (by omega) (ihy _)
        exact Nat.le_trans (by omega) (hmono xs _)
      · exact ih _ htl
  have hb := hle outRegions 0 hr
  omega


/-! ## 8. PlantGr5 Refutations (HIGH-K/L/M, MED-10..13, LOW-7..8) -/

/-- **PlantGr5 P16 refutation (1-word fake image)**: `[(e, SB)]` fails
    `CT_S0_V2` for ANY `cfg`, `step`, `pubMem`, `inv`, `retPC` (fails
    `checkBhbEntryV2` since `SB` is not `CLRBHB`, AND fails `ImageBound` if
    `step` executes past `e`). -/
theorem ctS0V2_refutes_P16_oneWord_sb (cfg : GradeConfig) (e retPC : BitVec 64)
    (step : StepRel) (pubMem : Nat → Prop) (inv : State → Prop) :
    ¬ CT_S0_V2 cfg [(e, 0xd50330ff#32)] step pubMem inv e retPC := by
  intro h
  have hbhb := h.2.2.2.2.2.2.2.1.2
  simp [checkBhbEntryV2, lookupWord] at hbhb

/-- **PlantGr5 P17 refutation (unguarded PAuth `RETAA` `0xd65f0bff#32`)**:
    fails `checkSlsAtAddrV2` (and thus `CT_S0_V2`) for EVERY `cfg`. -/
theorem ctS0V2_refutes_P17_retaa (cfg : GradeConfig) (step : StepRel)
    (pubMem : Nat → Prop) (inv : State → Prop) (entryPC retPC : BitVec 64) :
    ¬ CT_S0_V2 cfg [(0x1000#64, 0xd65f0bff#32)] step pubMem inv entryPC retPC := by
  intro h
  have hsls := h.2.2.2.2.2.1
  simp [checkSlsAtAddrV2, isSlsTransferV2, branchRegisterBase,
    lookupWord] at hsls

/-- **PlantGr5 P17 refutation (unguarded `BC.cond` `0x54000050#32`)**:
    fails `checkSpectreV1AtAddrV2` (and thus `CT_S0_V2`) for EVERY `cfg`. -/
theorem ctS0V2_refutes_P17_bccond (cfg : GradeConfig) (step : StepRel)
    (pubMem : Nat → Prop) (inv : State → Prop) (entryPC retPC : BitVec 64) :
    ¬ CT_S0_V2 cfg [(0x1000#64, 0x54000050#32)] step pubMem inv entryPC retPC := by
  intro h
  have hv1 := h.2.2.2.2.2.2.1
  simp [checkSpectreV1AtAddrV2, condBranchTargetV2, lookupWord] at hv1

/-- **PlantGr5 P18 refutation (`FMUL d0, d1, d2` `0x1e620820#32`)**:
    `insnOperandLocsV2` includes `Loc.vlow ⟨1, _⟩` and `Loc.vlow ⟨2, _⟩`, so
    secret FP operands outside the DIT window fail G5 in `CT1V2`. -/
theorem insnOperandLocsV2_catches_P18_fmul :
    Loc.vlow ⟨1, by decide⟩ ∈ insnOperandLocsV2 0x1e620820#32 ∧
    Loc.vlow ⟨2, by decide⟩ ∈ insnOperandLocsV2 0x1e620820#32 := by
  simp [insnOperandLocsV2, isSveSmeWordV2, isFpSimdWord, vlowLocOf5]

/-- **PlantGr5 P19 refutation (`wf_allMem` `[0, 2^64)`)**: exceeds
    `maxDeclSecretMemBytes`, failing `ResiduePolicy.WellFormedV2`. -/
theorem residuePolicyV2_refutes_P19_allMem (pol : ResiduePolicy) :
    ¬ ResiduePolicy.WellFormedV2 pol [⟨0, 2 ^ 64⟩] := by
  intro h
  have hcap := h.2
  simp [totalMemRegionBytes, maxDeclSecretMemBytes] at hcap

/-- **PlantGr5 P20 refutation**: in `FR0_V2`, a constant `checkVal := true`
    fails soundness whenever an output location can differ from `refState`
    (no free `spec := True` escape exists). -/
theorem fr0V2_refutes_P20_constTrue (s₀ : State) (step : StepRel)
    (inv : State → Prop) (checkPC retPC abortPC : BitVec 64)
    (refState : State → State) :
    ¬ FR0_V2 step inv checkPC retPC abortPC refState
        [.gpr ⟨0, by decide⟩] [] (fun _ _ => true) := by
  intro h
  have hsound := h.2.2.2.2.2.1
  let bad : State := { s₀ with regs := { s₀.regs with
      gpr := s₀.regs.gpr.set 0 ((refState s₀).regs.gpr[0] ^^^ 1#64) } }
  have hm := (hsound s₀ bad).mp rfl
  have h0 := hm.1 (.gpr ⟨0, by decide⟩) (List.mem_singleton_self _)
  have hgpr := congrArg (fun r => r.gpr[0]) h0
  simp [Loc.copy, bad] at hgpr
  have hbit := congrArg (fun x : BitVec 64 => x.getLsbD 0) hgpr
  simp at hbit

/-- **MED-13 non-vacuity**: register-only secrets (all memory public, secret
    in `x0`) satisfy `InvAdmissibleV2`! -/
theorem invAdmissibleV2_allows_regOnly_secret (s₀ : State) :
    InvAdmissibleV2 [] (fun _ => True) (fun _ => True) := by
  refine ⟨⟨s₀, { s₀ with regs := { s₀.regs with
      gpr := s₀.regs.gpr.set 0 (s₀.regs.gpr[0] ^^^ 1#64) } },
    trivial, trivial, ⟨rfl, ⟨(fun l hl => by cases hl), rfl, rfl⟩, fun _ _ => rfl⟩,
    Or.inr ⟨.gpr ⟨0, by decide⟩, by simp, ?_⟩⟩,
    fun _ _ _ _ => trivial⟩
  intro h
  have hgpr := congrArg (fun r => r.gpr[0]) h
  simp [Loc.copy] at hgpr
  have hbit := congrArg (fun x : BitVec 64 => x.getLsbD 0) hgpr
  simp at hbit


/-! ## 9. PlantGr6/7 & Parameter-Table Refutations (HIGH-N/O, MED-14, LOW-9/10) -/

/-- **PlantGr6 P21 refutation**: zero-size `outMem := [⟨0, 0⟩]` fails
    `OutSpecWellFormed` (and thus `FR2_V3`) for ANY `step`, `inv`, `abortPC`. -/
theorem fr2V3_refutes_P21_zeroSizeMem (step : StepRel) (inv : State → Prop)
    (abortPC : BitVec 64) :
    ¬ FR2_V3 step inv abortPC [] [⟨0, 0⟩] := by
  intro h
  have hpos := h.1.2.2.1 ⟨0, 0⟩ (List.mem_singleton_self _)
  simp at hpos

/-- **PlantGr6 P22 refutation**: zero-size `outMem := [⟨0, 0⟩]` fails
    `FR0_V3` (and `FR1_V3`) for ANY `step`, `inv`, `checkPC`, `abortPC`,
    `refState`, `checkVal`. -/
theorem fr0V3_refutes_P22_zeroSizeMem (step : StepRel) (inv : State → Prop)
    (checkPC abortPC : BitVec 64) (refState : State → State)
    (checkVal : State → State → Bool) :
    ¬ FR0_V3 step inv checkPC abortPC refState [] [⟨0, 0⟩] checkVal := by
  intro h
  have hpos := h.1.2.2.1 ⟨0, 0⟩ (List.mem_singleton_self _)
  simp at hpos

/-- **HIGH-O callee-saved escape refutation**: `outLocs := [x28]` fails
    `OutSpecWellFormed` (`x28 ∉ x0..x8`). -/
theorem outSpec_refutes_calleeSaved_x28 (outMem : List MemRegion) :
    ¬ OutSpecWellFormed [.gpr ⟨28, by decide⟩] outMem := by
  intro h
  have h28 := h.2.1 (.gpr ⟨28, by decide⟩) (List.mem_singleton_self _)
  simp [abiReturnRegLocs] at h28
  omega

/-- **PlantGr7 P23 refutation (HIGH-N)**: with ABI `ReturnFrom` (`x30 = e + 16`),
    `stepThenLeak e` CANNOT truncate at `e + 4` and FAILS `CT0V3` at step 2! -/
theorem ct0V3_refutes_P23_leakAfterFirst (s₀ : State) :
    let e : BitVec 64 := 0x1000#64
    let lr : BitVec 64 := 0x1010#64
    let inv : State → Prop := fun s => s.regs._PC = e ∧ s.regs.gpr[30] = lr
    ¬ CT0V3 (stepThenLeak e) [.gpr ⟨30, by decide⟩, .field .SP_EL0]
        pubAllExcept2000 inv := by
  intro e lr inv hct
  let s₁ : State := { s₀ with
      regs := { s₀.regs with _PC := e, gpr := s₀.regs.gpr.set 30 lr }
    , mem := s₀.mem.insert 0x2000 0#8 }
  let s₂ : State := { s₀ with
      regs := { s₀.regs with _PC := e, gpr := s₀.regs.gpr.set 30 lr }
    , mem := s₀.mem.insert 0x2000 1#8 }
  let m₁ : State := { s₁ with regs := { s₁.regs with _PC := e + 4#64 } }
  let m₂ : State := { s₂ with regs := { s₂.regs with _PC := e + 4#64 } }
  let t₁ : State := { m₁ with regs := { m₁.regs with _PC := m₁.regs._PC + 4#64 } }
  let t₂ : State := { m₂ with regs := { m₂.regs with _PC := m₂.regs._PC + 8#64 } }
  have hi₁ : inv s₁ := by simp [inv, s₁]
  have hi₂ : inv s₂ := by simp [inv, s₂]
  have hlow : LowEq (SecPolicy.ofLocs [.gpr ⟨30, by decide⟩, .field .SP_EL0] pubAllExcept2000)
      s₁ s₂ := by
    refine ⟨rfl, ⟨?_, rfl, rfl⟩, fun pa hpa => ?_⟩
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp only [Loc.copy, s₁, s₂]; congr 1; exact Vector.set_getElem_self (by decide)
      · rfl
    · simp only [SecPolicy.ofLocs, pubAllExcept2000] at hpa
      simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm hpa]
  have hne1 : ¬ ReturnFrom s₁ s₁ := fun h => by
    have := h.1; simp [s₁, e, lr] at this
  have hne1m : ¬ ReturnFrom s₁ m₁ := fun h => by
    have := h.1; simp [s₁, m₁, e, lr] at this
  have hne2 : ¬ ReturnFrom s₂ s₂ := fun h => by
    have := h.1; simp [s₂, e, lr] at this
  have hne2m : ¬ ReturnFrom s₂ m₂ := fun h => by
    have := h.1; simp [s₂, m₂, e, lr] at this
  have hr₁ : RunNBeforeHalt (stepThenLeak e) (ReturnFrom s₁) 2 s₁ t₁
      [gradeCycleObs s₁ m₁, gradeCycleObs m₁ t₁] :=
    RunNBeforeHalt.succ hne1 (by simp [stepThenLeak, s₁, m₁])
      (RunNBeforeHalt.succ hne1m (by simp [stepThenLeak, stepLeaky, m₁, t₁, s₁, e])
        (RunNBeforeHalt.zero t₁))
  have hr₂ : RunNBeforeHalt (stepThenLeak e) (ReturnFrom s₂) 2 s₂ t₂
      [gradeCycleObs s₂ m₂, gradeCycleObs m₂ t₂] :=
    RunNBeforeHalt.succ hne2 (by simp [stepThenLeak, s₂, m₂])
      (RunNBeforeHalt.succ hne2m (by simp [stepThenLeak, stepLeaky, m₂, t₂, s₂, e])
        (RunNBeforeHalt.zero t₂))
  have hpc := (hct.2.2.2.2 2 s₁ s₂ t₁ t₂ _ _ hi₁ hi₂ hlow hr₁ hr₂).2.1
  simp [t₁, t₂, m₁, m₂, e] at hpc

/-- **Parameter-table refutation (`step := False`)**: `CT0V3` rejects
    `step := False` (liveness requires a reachable `ReturnFrom`). -/
theorem ct0V3_refutes_stepFalse (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) :
    ¬ CT0V3 (fun _ _ => False) pub pubMem inv := by
  intro h
  rcases h.2.1 with ⟨n, s, t, obs, hi, hr⟩
  cases hr with
  | done hh => exact h.1.2.2.1 s hi hh
  | step _ hs _ => exact hs

/-- **MED-14 witness**: `LDR q0, [x5]` (`0x3dc000a0#32`) includes GPR `x5`
    in `insnOperandLocsV3`. -/
theorem insnOperandLocsV3_catches_fpLdSt_baseGpr :
    Loc.gpr ⟨5, by decide⟩ ∈ insnOperandLocsV3 0x3dc000a0#32 := by
  simp [insnOperandLocsV3, isOrrShiftedReg, isFpSimdLdSt, gprLocOf5]

/-- **LOW-9 witness**: `checkCodeClosedV3` rejects a non-terminal `NOP`
    (`0xd503201f#32`) whose fallthrough `a + 4` is missing from `img`. -/
theorem checkCodeClosedV3_rejects_missing_fallthrough :
    checkCodeClosedV3 [(0x1000#64, 0xd503201f#32)] 0x1000#64 = false := by
  simp [checkCodeClosedV3, checkCodeClosed, isNoFallthrough, branchRegisterBase,
    branchImmediateBase, lookupWord]


/-! ## 10. PlantGr8 P24 Refutation (HIGH-P closed) -/

/-- **PlantGr8 P24 refutation (HIGH-P)**: `stepThenLeak e` with
    `inv s := PC = e ∧ x30 = e + 4` and a non-RET instruction (`NOP`
    `0xd503201f#32`) at `e` FAILS `CT0V4` because `RunToReturn` requires
    the returning transition to execute a `RET*`/`ERET*` instruction! -/
theorem ct0V4_refutes_P24_x30Trunc :
    let e : BitVec 64 := 0x1000#64
    let img : CodeImage := [(e, 0xd503201f#32)]
    let inv : State → Prop := fun s => s.regs._PC = e ∧ s.regs.gpr[30] = e + 4#64
    ¬ CT0V4 img (stepThenLeak e) [.gpr ⟨30, by decide⟩, .field .SP_EL0]
        pubAllExcept2000 inv := by
  intro e img inv hct
  rcases hct.2.2.1 with ⟨n, s, t, obs, hi, hr⟩
  cases hr with
  | @ret _ _ w _ hlu hret _ _ =>
    have hpc : s.regs._PC = e := hi.1
    rw [hpc] at hlu
    simp [img, lookupImgWord] at hlu
    subst hlu
    simp [isRetWord] at hret
  | @step _ _ m _ _ _ hs hnm _ =>
    have hpc : s.regs._PC = e := hi.1
    simp only [stepThenLeak, hpc, ↓reduceIte] at hs
    subst hs
    exact hnm ⟨by simp [hi.2], rfl⟩


/-! ## 11. PlantGr9 P25 Refutation (HIGH-Q closed) -/

/-- **PlantGr9 P25 refutation (HIGH-Q)**: `inv` admitting both `PC = 0x1000`
    (non-RET reaching `x30 = 0x1004`) and `PC = 0x3000` (genuine RET) FAILS
    `CT0V5` because `∀-liveness` fails at the `0x1000` entry state! -/
theorem ct0V5_refutes_P25_nonRetReturnFrom (s₀ : State) :
    let img : CodeImage := [(0x3000#64, 0xd65f03c0#32)]
    let inv : State → Prop := fun s =>
      (s.regs._PC = 0x1000#64 ∨ s.regs._PC = 0x3000#64) ∧
      s.regs.gpr[30] = 0x1004#64
    ¬ CT0V5 img stepP25 [.gpr ⟨30, by decide⟩, .field .SP_EL0]
        pubAllExcept2000 inv := by
  intro img inv hct5
  let s : State := { s₀ with
      regs := { s₀.regs with _PC := 0x1000#64, gpr := s₀.regs.gpr.set 30 0x1004#64 } }
  have hi : inv s := ⟨Or.inl rfl, by simp [s]⟩
  rcases hct5.2 s hi with ⟨n, t, obs, hr⟩
  cases hr with
  | @ret _ _ w _ hlu _ _ _ =>
    simp [s, img, lookupImgWord] at hlu
  | @step _ _ m _ _ _ hs hnm _ =>
    simp only [stepP25, s, ↓reduceIte] at hs
    subst hs
    exact hnm ⟨by simp [s], rfl⟩


/-! ## 12. PlantGr12 Refutation (`MED-U''`: Public Pointer to Secret Key Buffer) -/

/-- **PlantGr12 `r2_key_public` refutation (MED-U'')**: a prototype with a
    public pointer to a 16-byte secret key buffer at `0x2000` puts `x0` in
    `pubInRegs` AND excludes `0x2000..0x200f` from `pubInMem` EVEN WHEN
    `basePubMem := fun _ => True`. -/
theorem ofProtoV2_refutes_P12_keyPublic :
    let p : AbiProtoV2 :=
      { args := [.ptr .pub .sec 0x2000 16]
      , basePubMem := fun _ => True
      , ret := .void
      , unchangedArgIndices := [] }
    Loc.gpr ⟨0, by decide⟩ ∈ (AbiSignature.ofProtoV2 p).pubInRegs ∧
    ¬ (AbiSignature.ofProtoV2 p).pubInMem 0x2000 := by
  intro p
  constructor
  · simp [AbiSignature.ofProtoV2, AbiProtoV2.pubArgLocsAux, p]
  · intro h
    apply h.1
    refine ⟨⟨0x2000, 16⟩, ?_, by decide, by decide⟩
    simp [AbiProtoV2.secretDataRegions, AbiProtoV2.argSecretRegions, p]


/-! ## 13. D2932 Regression Test: `isDitWordV2` 1-source DIT vs `PAC*`/`AUT*`/`XPAC*` -/

/-- **D2932**: `isDitWordV2` accepts Armv8.4-DIT 1-source instructions (`opcode2 = 00000`:
    `REV`, `REV16`, `REV32`, `RBIT`, `CLZ`, `CLS`) and rejects Armv8.3-PAuth
    `PAC*`/`AUT*`/`XPAC*` (`opcode2 = 00001`) and HINT-space PAC (`PACIA1716`). -/
theorem isDitWordV2_d2932_dit_1src_vs_pac_aut :
    -- Armv8.4-DIT 1-source forms (opcode2 = 00000) MUST classify DIT (true):
    isDitWordV2 0xdac00d08#32 = true ∧  -- REV X8, X8
    isDitWordV2 0x5ac00908#32 = true ∧  -- REV W8, W8
    isDitWordV2 0xdac00820#32 = true ∧  -- REV32 X0, X1
    isDitWordV2 0xdac00420#32 = true ∧  -- REV16 X0, X1
    isDitWordV2 0x5ac00420#32 = true ∧  -- REV16 W0, W1
    isDitWordV2 0xdac00020#32 = true ∧  -- RBIT X0, X1
    isDitWordV2 0x5ac00020#32 = true ∧  -- RBIT W0, W1
    isDitWordV2 0xdac01020#32 = true ∧  -- CLZ X0, X1
    isDitWordV2 0x5ac01020#32 = true ∧  -- CLZ W0, W1
    isDitWordV2 0xdac01420#32 = true ∧  -- CLS X0, X1
    isDitWordV2 0x5ac01420#32 = true ∧  -- CLS W0, W1
    -- Armv8.3-PAuth PAC*/AUT*/XPAC* (opcode2 = 00001) & HINT MUST classify false:
    isDitWordV2 0xdac10020#32 = false ∧ -- PACIA X0, X1
    isDitWordV2 0xdac10420#32 = false ∧ -- PACIB X0, X1
    isDitWordV2 0xdac10820#32 = false ∧ -- PACDA X0, X1
    isDitWordV2 0xdac10c20#32 = false ∧ -- PACDB X0, X1
    isDitWordV2 0xdac11020#32 = false ∧ -- AUTIA X0, X1
    isDitWordV2 0xdac11420#32 = false ∧ -- AUTIB X0, X1
    isDitWordV2 0xdac11820#32 = false ∧ -- AUTDA X0, X1
    isDitWordV2 0xdac11c20#32 = false ∧ -- AUTDB X0, X1
    isDitWordV2 0xdac123e0#32 = false ∧ -- PACIZA X0
    isDitWordV2 0xdac127e0#32 = false ∧ -- PACIZB X0
    isDitWordV2 0xdac12be0#32 = false ∧ -- PACDZA X0
    isDitWordV2 0xdac12fe0#32 = false ∧ -- PACDZB X0
    isDitWordV2 0xdac133e0#32 = false ∧ -- AUTIZA X0
    isDitWordV2 0xdac137e0#32 = false ∧ -- AUTIZB X0
    isDitWordV2 0xdac13be0#32 = false ∧ -- AUTDZA X0
    isDitWordV2 0xdac13fe0#32 = false ∧ -- AUTDZB X0
    isDitWordV2 0xdac143e0#32 = false ∧ -- XPACI X0
    isDitWordV2 0xdac147e0#32 = false ∧ -- XPACD X0
    isDitWordV2 0xd503211f#32 = false   -- PACIA1716 (HINT sys)
    := by decide

end CertiFFI.Grades.Witnesses
