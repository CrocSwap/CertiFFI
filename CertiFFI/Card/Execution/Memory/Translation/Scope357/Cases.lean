/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Translation.Scope357.CasesDefs
public import CertiFFI.Card.Execution.Memory.Translation.Scope357.Bits

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Forms.Impl IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Execution.Memory.Translation.Scope357
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000


open IsaWitness.Forms

theorem safe_call {α : Type} {c : State → Call α} {k : α → Prog}
    (ok : ∀ u, LandScopeQ357S u (c u)) (next : ∀ v, Safe (k v)) :
    Safe (.call c k) := fun _ => ⟨fun u _ => ok u, fun v => next v _⟩

theorem safe_eod {p : Prog} (bti : Bool) (h : Safe p) :
    Safe (Impl.EodCases.eodW bti p) := by
  cases bti
  · exact h
  · exact fun _ => ⟨⟨fun _ _ => ⟨⟨trivial, trivial⟩, trivial⟩, fun _ => h _⟩, h _⟩

theorem safe_prefix {p : Prog} (see : Int) (ks : List Nat) (h : Safe p) :
    Safe (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks p) := by
  suffices Safe (IsaWitness.Std.BtiStep.bumps ks p) from fun _ => this _
  induction ks with
  | nil => exact h
  | cons _ _ ih => exact ih

theorem safe_cases {F : Type} (body : Bool → F → Prog) (see : Int) (ks : List Nat)
    (enc : F → BitVec 32) (safe : ∀ b x, WordOK357S (enc x) → Safe (body b x)) :
    ∀ cs ∈ Impl.EodCases.cases body see ks, ∀ (real : Type) [SailReal real] (x : F),
      WordOK357S (enc x) → (cs.prog real x).CallArgs @LandScopeQ357S (fun _ => True) := by
  intro cs hc real _ x hw
  simp only [Impl.EodCases.cases, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl
  · exact safe_prefix see ks (safe false x hw) _
  · exact safe_prefix see ks (safe true x hw) _

end CertiFFI.Card.Execution.Memory.Translation.Scope357
