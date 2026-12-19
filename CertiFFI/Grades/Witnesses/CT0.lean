/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Witnesses.CT0Steps
public import CertiFFI.Grades.Lift

/-!
# CT0Full Non-Vacuity Witnesses & Plant Refutations (D1634, Deliverable 1)

Concrete witnesses over `IsaWitness.Std.State` (zero `sorry`, zero `axiom`,
zero `ArmFull` opens):
1. **Clean witness (`ct0Full_clean_witness`) + distinct-secret runs
   (`ct0Full_clean_distinct_secrets`, MED-2)**: a concrete transition advancing
   PC by 4 and emitting a `memWrite` at PA `0x1000` carrying a secret byte
   payload from `pa = 0x2000`. Proves `TwoRunStepFull` and `CT0Full`, and
   instantiates two concrete distinct-secret `RunToHalt` executions.
2. **Leaky branch witness (`ct0Full_leaky_witness`)**: branches to `PC + 4` vs
   `PC + 8` on the secret byte at `0x2000` -> `¬ CT0Full`.
3. **Stuck-machine refutation (`ct0Full_stuck_fails`, HIGH-1)**: secret=0 steps
   as a no-op while secret=1 is stuck -> `¬ CT0Full` for ANY `halt` predicate.
4. **Length-leak refutation (`ct0Full_length_leak_fails`, HIGH-1)**: secret=0
   halts in 0 steps while secret=1 halts in 1 step -> `¬ CT0Full`.
5. **Policy well-formedness refutation (`not_wellFormed_eqPolicy`, HIGH-2)**:
   whole-state-equality `eqPolicy` fails `SecPolicy.WellFormed`.
-/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace CertiFFI.Grades.Witnesses
set_option autoImplicit false

private theorem pc_ne_add4 (x : BitVec 64) : x ≠ x + 4#64 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  simp [BitVec.toNat_add] at h1
  omega

private theorem add4_ne_add8 (x : BitVec 64) : x + 4#64 ≠ x + 8#64 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  simp [BitVec.toNat_add] at h1
  omega

private theorem eventDelta_push (s : State) (e : Event) :
    gradeEventDelta s { s with regs := { s.regs with _PC := s.regs._PC + 4#64 }
                             , events := s.events.push e } = [e] := by
  unfold gradeEventDelta
  simp [Array.toList_extract]

theorem ct0Full_clean_twoRun :
    TwoRunStepFull stepClean [] pubAllExcept2000 (fun _ => True) := by
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ t₁ t₂ _ _ hlow hs₁ hs₂
    subst hs₁; subst hs₂
    refine ⟨?_, ?_, trivial, trivial⟩
    · unfold gradeCycleObs
      rw [eventDelta_push, eventDelta_push, hlow.1]
      rfl
    · refine ⟨by simp [hlow.1], ?_, fun pa hpa => hlow.2.2 pa hpa⟩
      exact ⟨(fun l hl => by cases hl), hlow.2.1.2.1, hlow.2.1.2.2⟩
  · intro s₁ s₂ _ _ _
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

theorem ct0Full_clean_haltLowDet (pc0 : BitVec 64) :
    HaltLowDet ct0TestPolicy (fun _ => True) (haltAt4 pc0) := by
  intro s₁ s₂ _ _ hlow
  simp [haltAt4, hlow.1]

/-- **Clean CT0Full witness**: `stepClean` satisfies full-run `CT0Full`. -/
theorem ct0Full_clean_witness (pc0 : BitVec 64) :
    CT0Full stepClean [] pubAllExcept2000 (fun _ => True) (haltAt4 pc0) :=
  ct0Full_of_twoRunStepFull ct0Full_clean_twoRun (ct0Full_clean_haltLowDet pc0)

/-- **Distinct-secret non-vacuity (MED-2)**: concrete `s₁, s₂` differing at
    secret PA `0x2000` (`0#8` vs `1#8`), low-equivalent under `ct0TestPolicy`,
    both executing full 1-step `RunToHalt` runs with identical trace and final
    PC. -/
theorem ct0Full_clean_distinct_secrets (s₀ : State) :
    ∃ s₁ s₂ t₁ t₂ obs₁ obs₂,
      LowEq ct0TestPolicy s₁ s₂ ∧
      s₁.mem.get? 0x2000 ≠ s₂.mem.get? 0x2000 ∧
      RunToHalt stepClean (haltAt4 s₀.regs._PC) 1 s₁ t₁ obs₁ ∧
      RunToHalt stepClean (haltAt4 s₀.regs._PC) 1 s₂ t₂ obs₂ ∧
      obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC := by
  let s₁ : State := { s₀ with mem := s₀.mem.insert 0x2000 0#8 }
  let s₂ : State := { s₀ with mem := s₀.mem.insert 0x2000 1#8 }
  let ev₁ : Event :=
    .memWrite 0x1000 1 (some 0x1000) (.AK_explicit ⟨.AV_plain, .AS_normal⟩)
      (s₁.mem.get? 0x2000) none
  let ev₂ : Event :=
    .memWrite 0x1000 1 (some 0x1000) (.AK_explicit ⟨.AV_plain, .AS_normal⟩)
      (s₂.mem.get? 0x2000) none
  let t₁ : State :=
    { s₁ with regs := { s₁.regs with _PC := s₁.regs._PC + 4#64 }
            , events := s₁.events.push ev₁ }
  let t₂ : State :=
    { s₂ with regs := { s₂.regs with _PC := s₂.regs._PC + 4#64 }
            , events := s₂.events.push ev₂ }
  have hlow : LowEq ct0TestPolicy s₁ s₂ := by
    refine ⟨rfl, ⟨(fun l hl => by cases hl), rfl, rfl⟩, fun pa hpa => ?_⟩
    simp only [ct0TestPolicy, SecPolicy.ofLocs, pubAllExcept2000] at hpa
    simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm hpa]
  have hr₁ : RunToHalt stepClean (haltAt4 s₀.regs._PC) 1 s₁ t₁ [gradeCycleObs s₁ t₁] :=
    RunToHalt.step (pc_ne_add4 s₀.regs._PC) rfl (RunToHalt.done rfl)
  have hr₂ : RunToHalt stepClean (haltAt4 s₀.regs._PC) 1 s₂ t₂ [gradeCycleObs s₂ t₂] :=
    RunToHalt.step (pc_ne_add4 s₀.regs._PC) rfl (RunToHalt.done rfl)
  have hct :=
    (ct0Full_clean_witness s₀.regs._PC).1 1 1 s₁ s₂ t₁ t₂ _ _ trivial trivial hlow hr₁ hr₂
  exact ⟨s₁, s₂, t₁, t₂, [gradeCycleObs s₁ t₁], [gradeCycleObs s₂ t₂],
    hlow, by simp [s₁, s₂], hr₁, hr₂, hct.2.1, hct.2.2⟩

/-- **Leaky CT0Full witness**: `stepLeaky` violates `CT0Full` via final-PC leak. -/
theorem ct0Full_leaky_witness (s₀ : State) :
    ¬ CT0Full stepLeaky [] pubAllExcept2000 (fun _ => True)
        (haltBranchTarget s₀.regs._PC) := by
  intro hct
  let s₁ : State := { s₀ with mem := s₀.mem.insert 0x2000 0#8 }
  let s₂ : State := { s₀ with mem := s₀.mem.insert 0x2000 1#8 }
  let t₁ : State := { s₁ with regs := { s₁.regs with _PC := s₁.regs._PC + 4#64 } }
  let t₂ : State := { s₂ with regs := { s₂.regs with _PC := s₂.regs._PC + 8#64 } }
  have hlow : LowEq ct0TestPolicy s₁ s₂ := by
    refine ⟨rfl, ⟨(fun l hl => by cases hl), rfl, rfl⟩, fun pa hpa => ?_⟩
    simp only [ct0TestPolicy, SecPolicy.ofLocs, pubAllExcept2000] at hpa
    simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm hpa]
  have hnh₁ : ¬ haltBranchTarget s₀.regs._PC s₁ := by
    rintro (h4 | h8)
    · exact pc_ne_add4 s₀.regs._PC h4
    · have h1 := congrArg BitVec.toNat h8
      simp [s₁, BitVec.toNat_add] at h1
      omega
  have hnh₂ : ¬ haltBranchTarget s₀.regs._PC s₂ := by
    rintro (h4 | h8)
    · exact pc_ne_add4 s₀.regs._PC h4
    · have h1 := congrArg BitVec.toNat h8
      simp [s₂, BitVec.toNat_add] at h1
      omega
  have hr₁ : RunToHalt stepLeaky (haltBranchTarget s₀.regs._PC) 1 s₁ t₁ [gradeCycleObs s₁ t₁] :=
    RunToHalt.step hnh₁ (by simp [stepLeaky, s₁, t₁]) (RunToHalt.done (Or.inl rfl))
  have hr₂ : RunToHalt stepLeaky (haltBranchTarget s₀.regs._PC) 1 s₂ t₂ [gradeCycleObs s₂ t₂] :=
    RunToHalt.step hnh₂ (by simp [stepLeaky, s₂, t₂]) (RunToHalt.done (Or.inr rfl))
  have hpc := (hct.1 1 1 s₁ s₂ t₁ t₂ _ _ trivial trivial hlow hr₁ hr₂).2.2
  exact add4_ne_add8 s₀.regs._PC hpc

/-- **Stuck-machine refutation (HIGH-1)**: `stepStuck` fails `CT0Full` for ANY
    `halt` predicate. -/
theorem ct0Full_stuck_fails (s₀ : State) (halt : State → Prop) :
    ¬ CT0Full stepStuck [] pubAllExcept2000 (fun _ => True) halt := by
  intro hct
  let s₁ : State := { s₀ with mem := s₀.mem.insert 0x2000 0#8 }
  let s₂ : State := { s₀ with mem := s₀.mem.insert 0x2000 1#8 }
  have hlow : LowEq ct0TestPolicy s₁ s₂ := by
    refine ⟨rfl, ⟨(fun l hl => by cases hl), rfl, rfl⟩, fun pa hpa => ?_⟩
    simp only [ct0TestPolicy, SecPolicy.ofLocs, pubAllExcept2000] at hpa
    simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm hpa]
  have hprog :=
    hct.2.2 0 s₁ s₂ s₁ s₂ [] [] trivial trivial hlow (RunN.zero s₁) (RunN.zero s₂)
  obtain ⟨u₂, hu₂⟩ := hprog.mp ⟨s₁, by simp [stepStuck, s₁]⟩
  simp [stepStuck, s₂] at hu₂

/-- **Length-leak refutation (HIGH-1)**: secret=0 halts in 0 steps while
    secret=1 halts in 1 step -> violates `CT0Full`. -/
theorem ct0Full_length_leak_fails (s₀ : State) :
    ¬ CT0Full stepAdv4 [] pubAllExcept2000 (fun _ => True)
        (haltLenLeak s₀.regs._PC) := by
  intro hct
  let s₁ : State := { s₀ with mem := s₀.mem.insert 0x2000 0#8 }
  let s₂ : State := { s₀ with mem := s₀.mem.insert 0x2000 1#8 }
  let t₂ : State := { s₂ with regs := { s₂.regs with _PC := s₂.regs._PC + 4#64 } }
  have hlow : LowEq ct0TestPolicy s₁ s₂ := by
    refine ⟨rfl, ⟨(fun l hl => by cases hl), rfl, rfl⟩, fun pa hpa => ?_⟩
    simp only [ct0TestPolicy, SecPolicy.ofLocs, pubAllExcept2000] at hpa
    simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm hpa]
  have hr₁ : RunToHalt stepAdv4 (haltLenLeak s₀.regs._PC) 0 s₁ s₁ [] :=
    RunToHalt.done (Or.inl ⟨by simp [s₁], rfl⟩)
  have hnh₂ : ¬ haltLenLeak s₀.regs._PC s₂ := by
    rintro (⟨h0, _⟩ | h4)
    · simp [s₂] at h0
    · exact pc_ne_add4 s₀.regs._PC h4
  have hr₂ : RunToHalt stepAdv4 (haltLenLeak s₀.regs._PC) 1 s₂ t₂ [gradeCycleObs s₂ t₂] :=
    RunToHalt.step hnh₂ rfl (RunToHalt.done (Or.inr rfl))
  have h01 := (hct.1 0 1 s₁ s₂ s₁ t₂ [] _ trivial trivial hlow hr₁ hr₂).1
  exact Nat.zero_ne_one h01

/-- **Policy well-formedness refutation (HIGH-2)**: whole-state-equality
    `eqPolicy` (PlantGr P2) cannot be well-formed because `SecPolicy.ofLocs`
    only constrains `regs`, `choiceState`, and `choiceOcc` — never `mem`. -/
theorem not_wellFormed_eqPolicy (s₀ : State) :
    ¬ SecPolicy.WellFormed { pubMem := fun _ => True, pubRegEq := fun s₁ s₂ => s₁ = s₂ } := by
  rintro ⟨pub, pubMem, heq⟩
  let s₁ : State := { s₀ with mem := s₀.mem.insert 0x2000 0#8 }
  let s₂ : State := { s₀ with mem := s₀.mem.insert 0x2000 1#8 }
  have hfun1 : (s₁ = s₁) = (SecPolicy.ofLocs pub pubMem).pubRegEq s₁ s₁ :=
    congrFun (congrFun (congrArg SecPolicy.pubRegEq heq) s₁) s₁
  have hreg : (SecPolicy.ofLocs pub pubMem).pubRegEq s₁ s₂ := hfun1.mp rfl
  have hfun2 : (s₁ = s₂) = (SecPolicy.ofLocs pub pubMem).pubRegEq s₁ s₂ :=
    congrFun (congrFun (congrArg SecPolicy.pubRegEq heq) s₁) s₂
  have hs12 : s₁ = s₂ := hfun2.mpr hreg
  have hm := congrArg (fun s : State => s.mem.get? 0x2000) hs12
  simp [s₁, s₂] at hm


/-- **Canonical CT0ToReturn clean witness (HIGH-3 + LOW-4)**: `stepClean`
    (using explicit data store `AK_explicit`) satisfies `CT0ToReturn` for any
    public return address `retPC`. -/
theorem ct0ToReturn_clean_witness (retPC : BitVec 64) :
    CT0ToReturn stepClean [] pubAllExcept2000 (fun _ => True) retPC :=
  ct0ToReturn_of_twoRunStepFull retPC ct0Full_clean_twoRun

/-- **Universal leaky refutation (HIGH-3, closes PlantGr2 P3 & P4)**:
    `stepLeaky` fails `CT0ToReturn` for EVERY `retPC : BitVec 64` (even an
    unreachable or immediate `retPC`) via prefix PC divergence at `n = 1`. -/
theorem ct0ToReturn_leaky_fails_all_retPC (s₀ : State) (retPC : BitVec 64) :
    ¬ CT0ToReturn stepLeaky [] pubAllExcept2000 (fun _ => True) retPC := by
  intro hct
  let s₁ : State := { s₀ with mem := s₀.mem.insert 0x2000 0#8 }
  let s₂ : State := { s₀ with mem := s₀.mem.insert 0x2000 1#8 }
  let t₁ : State := { s₁ with regs := { s₁.regs with _PC := s₁.regs._PC + 4#64 } }
  let t₂ : State := { s₂ with regs := { s₂.regs with _PC := s₂.regs._PC + 8#64 } }
  have hlow : LowEq ct0TestPolicy s₁ s₂ := by
    refine ⟨rfl, ⟨(fun l hl => by cases hl), rfl, rfl⟩, fun pa hpa => ?_⟩
    simp only [ct0TestPolicy, SecPolicy.ofLocs, pubAllExcept2000] at hpa
    simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm hpa]
  have hr₁ : RunN stepLeaky 1 s₁ t₁ [gradeCycleObs s₁ t₁] :=
    RunN.succ (by simp [stepLeaky, s₁, t₁]) (RunN.zero t₁)
  have hr₂ : RunN stepLeaky 1 s₂ t₂ [gradeCycleObs s₂ t₂] :=
    RunN.succ (by simp [stepLeaky, s₂, t₂]) (RunN.zero t₂)
  have hpc := (hct.2.2 1 s₁ s₂ t₁ t₂ _ _ trivial trivial hlow hr₁ hr₂).2.1
  exact add4_ne_add8 s₀.regs._PC hpc

/-- **Stuck-machine refutation on CT0ToReturn**: `stepStuck` fails
    `CT0ToReturn` for EVERY `retPC : BitVec 64`. -/
theorem ct0ToReturn_stuck_fails (s₀ : State) (retPC : BitVec 64) :
    ¬ CT0ToReturn stepStuck [] pubAllExcept2000 (fun _ => True) retPC := by
  intro hct
  let s₁ : State := { s₀ with mem := s₀.mem.insert 0x2000 0#8 }
  let s₂ : State := { s₀ with mem := s₀.mem.insert 0x2000 1#8 }
  have hlow : LowEq ct0TestPolicy s₁ s₂ := by
    refine ⟨rfl, ⟨(fun l hl => by cases hl), rfl, rfl⟩, fun pa hpa => ?_⟩
    simp only [ct0TestPolicy, SecPolicy.ofLocs, pubAllExcept2000] at hpa
    simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm hpa]
  have hprog :=
    (hct.2.2 0 s₁ s₂ s₁ s₂ [] [] trivial trivial hlow (RunN.zero s₁) (RunN.zero s₂)).2.2
  obtain ⟨u₂, hu₂⟩ := hprog.mp ⟨s₁, by simp [stepStuck, s₁]⟩
  simp [stepStuck, s₂] at hu₂

end CertiFFI.Grades.Witnesses
