/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.LeakKey
public import CertiFFI.Card.Rules.Release.Export.CT.V1
public import IsaWitness.Cycle.Interface.UserDataTraceV2
import IsaWitness.ModelIface.Step.Export.HalfA6
import IsaWitness.Release.Export.SveV1.Step

public noncomputable section
open CertiFFI.Card.Rules.Release.CT.Layout
open CertiFFI.Card.Rules.Release.CT.Run
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.CT
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false

variable {l : Layout} {s t : State}

/-- Entry agreement implies the existing physical low equivalence on the eight-byte region.
The pilot additionally fixes every initial register and the event prefix. -/
theorem Related.low (h : Related l s t) :
    Leak.LowEq (fun p => l.inputPA ≤ p ∧ p < l.inputPA + 8) s t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine ⟨?_, fun p hp => h.publicMem p (by unfold PublicByte; omega), ?_⟩
  · rw [← h.control]
    exact (Leak.userContentOf_self s.regs).symm
  · rw [← h.control]

theorem covered_noSve {es : List Event} (h : Covered es) : NoSveDataEventsV2 es := by
  intro e he
  have seen : slot e ≠ none := fun hn => h (List.mem_map.mpr ⟨e, he, hn⟩)
  cases e with
  | memRead _ _ _ k _ =>
    cases k with
    | AK_arch a => cases a <;> first | exact (seen rfl).elim | exact True.intro
    | _ => first | exact (seen rfl).elim | exact True.intro
  | memWrite _ _ _ k _ _ =>
    cases k with
    | AK_arch a => cases a <;> first | exact (seen rfl).elim | exact True.intro
    | _ => first | exact (seen rfl).elim | exact True.intro
  | _ => exact True.intro

/-- Both streaming flags are excluded for every instruction including the terminal RET. -/
theorem Run.noSve {real : Type} [SailReal real] {i : Nat} {xs : List Tick}
    (h : Run real l t i s xs) : NoSveDataEventsV2 (Leak.eventDelta s t) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨es, cut, _⟩ := h.coverage
  rw [cut.delta]
  exact covered_noSve cut.2

end CertiFFI.Card.Rules.Release.CT
