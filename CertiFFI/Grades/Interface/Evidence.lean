/- SPDX-License-Identifier: Apache-2.0 -/
/- DRAFT DEFINITIONS. DO NOT BUILD A CLAIM ON THEM.
   Some of these definitions differ from the text of our security-grades standard (v2),
   others share a gap with that text. We found this by reading, not by a proof in Lean.
   Some can hold for code that does not have the property.
   No claim that README.md or docs/MATRIX.md names uses this file. Other modules here do.
   "Canonical", "closed" and "valid release claim" below refer to earlier reviews, not to a finished definition.
   Known gaps in this file, perhaps not all: CT_T_Admissible compares typed-in numbers and is no evidence by itself; CT_P compares leak values, not distributions, and holds for any code if the leak function is constant. -/
module
public import CertiFFI.Grades.Interface.CT0

/-!
# CT-T Empirical Timing Ledger Format & CT-P Physical Leakage Interface (D1640, [F])

- `TimingEvidence` / `CT_T_Admissible`: empirical microarchitectural timing
  beyond DIT (cache-line, prefetcher, DMP, frequency scaling — empirical only,
  never claimed as a formal theorem).
- `PhysLeakModel` / `CT_P`: physical power/EM side-channel interface (on demand;
  needs masked code).
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace CertiFFI.Grades
set_option autoImplicit false

/-- **CT-T** empirical timing-leakage evidence record (dudect / Welch's t-test). -/
structure TimingEvidence where
  testName : String
  binarySha256 : String
  samplesPerClass : Nat
  maxAbsTStatMilli : Nat
  thresholdMilli : Nat
  cpuMask : String
  ditEnabled : Bool
  rawLogSha256 : String

/-- Admissibility check for a CT-T empirical timing evidence record. -/
def CT_T_Admissible (ev : TimingEvidence) : Prop :=
  ev.samplesPerClass ≥ 1000000 ∧
  ev.thresholdMilli ≤ 4500 ∧
  ev.maxAbsTStatMilli < ev.thresholdMilli

/-- **CT-P** physical side-channel leakage model (power / EM / probing). -/
structure PhysLeakModel (Obs : Type) where
  stepLeak : State → State → Obs

/-- **CT-P (Physical Side-Channel Grade, on-demand interface)**. -/
def CT_P {Obs : Type} (M : PhysLeakModel Obs) (step : StepRel)
    (pub : List Loc) (pubMem : Nat → Prop) (inv : State → Prop) : Prop :=
  ∀ s₁ s₂ t₁ t₂, inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
    step s₁ t₁ → step s₂ t₂ → M.stepLeak s₁ t₁ = M.stepLeak s₂ t₂


/-! ## MED-4 & LOW-1 Scope Notices (Additive)

* **MED-4 (research/on-demand interface)**: `CT_P` / `PhysLeakModel` above is a
  research / on-demand interface only (arbitrary `Obs` and `stepLeak` are
  unconstrained) and CANNOT appear in a release security-grade claim.
* **LOW-1 (`CT_T_Admissible`)**: `CT_T_Admissible` checks only sample count and
  Welch `|t|` threshold (it does not validate `ditEnabled`, `cpuMask`, or
  SHA-256 hash formats); per `security-grades-approved.md`, `CT-T` is empirical
  evidence only and is never claimed as a Lean theorem.
-/

end CertiFFI.Grades
