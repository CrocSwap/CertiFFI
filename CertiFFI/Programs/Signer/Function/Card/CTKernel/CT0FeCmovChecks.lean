/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0MixedLeaf
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeCmovCT1
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LeafForms


/-! Static decode and register checks for the FeCmov leaf. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeCmov
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.ScalarStore
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CT0KernelEnv CT0ScIsZero
open CertiFFI.Card.Walk.Listing
open IsaWitness.Forms.Impl IsaWitness.Release.TwoRun
open CT0LdpCard CT0HundCard
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 7000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config




open CtFeCmov CT0MixedLeaf
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open CycleKeepsUserOk CycleKeepsUserSplitPT CycleKeepsUserSplitPL S3RebuildCfg S3Rebuild SvebM1b
open IsaWitness.Std.Cycle.InstrFrame

def mask (i : Nat) := i != 0 && i != 1 && i != 30
def load (k : Nat) := k = 0 ∨ k = 13
def store (k : Nat) := k = 9 ∨ k = 14 ∨ k = 20 ∨ k = 24
def single (k : Nat) := k = 2 ∨ k = 10 ∨ k = 15 ∨ k = 21
def leaf : Shape := ⟨listing,25,mask,load,store,single⟩

local instance (k : Nat) : Decidable (load k ∨ store k ∨ single k) := by
  unfold load store single
  infer_instance

private def memory (k : Nat) := decide (load k ∨ store k ∨ single k)

private theorem isMem {k : Nat} (h : load k ∨ store k ∨ single k) : memory k = true :=
  decide_eq_true h

private theorem isReg {k : Nat} (hl : ¬ load k) (hs : ¬ store k) (hr : ¬ single k) : memory k = false :=
  decide_eq_false (not_or.mpr ⟨hl,not_or.mpr ⟨hs,hr⟩⟩)

theorem checked : leaf.Checked := by
  constructor
  · rfl
  · rfl
  · simp [leaf,load]
  · simp [leaf,single]
  · simp [leaf,store]
  · intro i h
    simp [leaf,mask,callerGpr,scIsZeroSecGpr] at *
    omega
  · intro i h
    simp [leaf,mask,scIsZeroSecGpr] at *
    omega
  · intro k h
    rcases h with rfl|rfl <;> decide +kernel
  · intro k h
    rcases h with rfl|rfl <;> decide +kernel
  · intro k h
    rcases h with rfl|rfl <;> decide +kernel
  · intro k h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  · intro k h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  · intro k hk hl hs hr
    change ¬ single k at hr
    unfold single at hr
    change k < 25 at hk
    change ¬ load k at hl
    change ¬ store k at hs
    unfold load at hl
    unfold store at hs
    have h : k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 11 ∨ k = 12 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 22 ∨ k = 23 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      <;> decide +kernel

private def accepted (k : Nat) := CT0LeafForms.accepts (memory k) (words k)

private theorem span : CT0LeafForms.Span accepted 0 25 := by
  refine CT0LeafForms.Span.join 12 (CT0LeafForms.Span.ofAll (by decide +kernel)) ?_
  refine CT0LeafForms.Span.join 24 (CT0LeafForms.Span.ofAll (by decide +kernel)) ?_
  exact CT0LeafForms.Span.ofAll (by decide +kernel)

theorem safe : leaf.Safe := by
  constructor
  · intro k h
    have m := isMem (k := k) h
    have bound : k < 25 := by
      change load k ∨ store k ∨ single k at h
      unfold load store single at h
      omega
    have ok := span k (Nat.zero_le _) bound
    unfold accepted at ok
    rw [m] at ok
    exact CT0LeafForms.mem ok
  · intro k hk hl hs hr
    have ok := span k (Nat.zero_le _) hk
    unfold accepted at ok
    rw [isReg (k := k) hl hs hr] at ok
    exact CT0LeafForms.reg ok
  · intro k h
    rcases h with rfl|rfl <;> decide +kernel
  · intro k h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  · intro k h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  · intro k hk
    exact CertiFFI.Card.Walk.OpStep.continues_of_ok (List.all_eq_true.mp
      (show (List.range 25).all (fun k => CertiFFI.Card.Walk.OpStep.wordContinuesOk (listing.words k)) = true by
        decide +kernel) k (List.mem_range.mpr hk))

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeCmov
end
