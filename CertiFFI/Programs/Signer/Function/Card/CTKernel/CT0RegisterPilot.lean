/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.RegisterSites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Dispatch
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RetiredPrivacy
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeNorm
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGeCmov

/-! Joint replay and CT0 rules for register operations in the two pilot callees. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RegisterPilot
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Entry CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
open CT0Route CT0ScIsZero CT0Decode
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

structure Leaf (op : Listing.Op) : Prop where
  noData : shape op = .noData
  check : pilotCheck op = true
  straight : ∀ x, op ≠ .condBranch x
  replay : ∀ (P : VA → Prop) (p : RunStep), SiteProof P p op.encode

variable {op : Listing.Op} {E : Env} {P : VA → Prop} {p : RunStep} {align : Nat}

/-- The exact operation and pre-state are selected by the same retirement for
both consumers. The CT0 setup follows the actual transition. -/
theorem Leaf.project (leaf : Leaf op) (rec : Retired E P p op align) :
    SiteProof P p op.encode ∧
      ∀ (point : Point) (c : Context), UserCycle Rat fullInventory p.pre p.post →
        Setup c.r0 (seeReset p.pre) → p.post.regs.PSTATE.BTYPE = 0#2 →
        (rule point op).view c E p.pre ∧ Setup c.r0 (seeReset p.post) := by
  refine ⟨leaf.replay P p,?_⟩
  intro point c cyc init zero
  refine pilotStep point leaf.check (atPilotAlign rec (.inr leaf.noData)) ?_ ?_ cyc init zero
  · intro d hd
    rw [leaf.noData] at hd
    cases hd
  exact fun x eq => (leaf.straight x eq).elim

local macro "register_leaf" : tactic => `(tactic| (
  refine ⟨rfl,by decide +kernel,(by intro x h; cases h),?_⟩
  intro P p m a rel stop R ok h _
  have kit := h.kit
  have sub := h.reads
  have ref := h.ref
  have act := h.act
  register_site kit, sub, ref, act))

theorem movk : Leaf (CtFeNorm.operands 2) := by register_leaf
theorem movn : Leaf (CtFeNorm.operands 4) := by register_leaf
theorem addsShift : Leaf (CtFeNorm.operands 5) := by register_leaf
theorem adcs {k : Nat} (h : k = 6 ∨ k = 7 ∨ k = 8) : Leaf (CtFeNorm.operands k) := by
  rcases h with rfl|rfl|rfl <;> register_leaf
theorem sbfm : Leaf (CtGeCmov.operands 12) := by register_leaf

/-- Check coverage against the generated listings, not just a sample of
encodings. More occurrences require new evidence before this proof can pass. -/
def selected : Listing.Op → Bool
  | .movk _ | .movn _ | .addsShift _ | .adcs _ | .sbfm _ => true
  | _ => false

theorem norm {k : Nat} (hk : k < CtFeNorm.count)
    (sel : selected (CtFeNorm.operands k) = true) : Leaf (CtFeNorm.operands k) := by
  have checked : ∀ i : Fin CtFeNorm.count, selected (CtFeNorm.operands i.val) = true →
      i.val = 2 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by
    decide +kernel
  have h := checked ⟨k,hk⟩ sel
  dsimp only at h
  rcases h with rfl|rfl|rfl|hs
  · exact movk
  · exact movn
  · exact addsShift
  exact adcs hs

theorem cmov {k : Nat} (hk : k < CtGeCmov.count)
    (sel : selected (CtGeCmov.operands k) = true) : Leaf (CtGeCmov.operands k) := by
  have checked : ∀ i : Fin CtGeCmov.count, selected (CtGeCmov.operands i.val) = true →
      i.val = 12 := by decide +kernel
  obtain rfl : k = 12 := checked ⟨k,hk⟩ sel
  exact sbfm

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RegisterPilot
end
