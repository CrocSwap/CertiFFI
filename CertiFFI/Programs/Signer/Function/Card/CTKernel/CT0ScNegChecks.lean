/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PairViews
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScNegCT1
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScNegBlocks


/-! Static decode and register checks for the ScNeg leaf. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScNeg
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
open CertiFFI.Card.Rules.Release.TwoRun.StpWord
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CT0KernelEnv CT0ScIsZero
open CertiFFI.Card.Walk.Listing
open IsaWitness.Forms.Impl IsaWitness.Release.TwoRun
open CT0LdpCard CT0HundCard
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 7000000
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.arch_ArchFacts_Debug_Config




open CtScNeg CT0PairLeaf
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open CycleKeepsUserOk CycleKeepsUserSplitPT CycleKeepsUserSplitPL S3RebuildCfg S3Rebuild SvebM1b
open IsaWitness.Std.Cycle.InstrFrame

def mask (i : Nat) := i != 0 && i != 1 && i != 30
def load (k : Nat) := k = 1 ∨ k = 16
def store (k : Nat) := k = 29 ∨ k = 32
def leaf : Shape := ⟨listing,33,mask,load,store,fun _ => none⟩

theorem checked : leaf.Checked := by
  constructor
  · rfl
  · rfl
  · simp [leaf,load]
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
    rcases h with rfl|rfl <;> decide +kernel
  · have valid : ∀ i : Fin 33, i.val ≠ 1 → i.val ≠ 16 → i.val ≠ 29 → i.val ≠ 32 →
        (operands i.val).encode = words i.val ∧ CT0Reg.checkMore mask (operands i.val) = true := by
      decide +kernel
    intro k hk hl hs
    change ¬ load k at hl
    change ¬ store k at hs
    unfold load at hl
    unfold store at hs
    exact valid ⟨k,hk⟩ (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)

private def memClear (k : Nat) : Prop :=
  FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ walkLocs) (words k)
private def regClear (k : Nat) : Prop :=
  FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (walkLocs ++ g4Locs)) (words k)

private theorem clear1 : memClear 1 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear16 : memClear 16 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear29 : memClear 29 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear32 : memClear 32 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear0 : regClear 0 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear2 : regClear 2 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear3 : regClear 3 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear4 : regClear 4 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear5 : regClear 5 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear6 : regClear 6 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear7 : regClear 7 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear8 : regClear 8 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear9 : regClear 9 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear10 : regClear 10 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear11 : regClear 11 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear12 : regClear 12 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear13 : regClear 13 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear14 : regClear 14 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear15 : regClear 15 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear17 : regClear 17 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear18 : regClear 18 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear19 : regClear 19 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear20 : regClear 20 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear21 : regClear 21 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear22 : regClear 22 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear23 : regClear 23 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear24 : regClear 24 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear25 : regClear 25 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear26 : regClear 26 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear27 : regClear 27 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear28 : regClear 28 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear30 : regClear 30 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear31 : regClear 31 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem safe : leaf.Safe := by
  constructor
  · intro k h
    rcases h with (rfl|rfl) | (rfl|rfl)
    · exact clear1
    · exact clear16
    · exact clear29
    · exact clear32
  · intro k hk hl hs
    change k < 33 at hk
    change ¬ load k at hl
    change ¬ store k at hs
    unfold load at hl
    unfold store at hs
    have h : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 30 ∨ k = 31 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact clear0
    · exact clear2
    · exact clear3
    · exact clear4
    · exact clear5
    · exact clear6
    · exact clear7
    · exact clear8
    · exact clear9
    · exact clear10
    · exact clear11
    · exact clear12
    · exact clear13
    · exact clear14
    · exact clear15
    · exact clear17
    · exact clear18
    · exact clear19
    · exact clear20
    · exact clear21
    · exact clear22
    · exact clear23
    · exact clear24
    · exact clear25
    · exact clear26
    · exact clear27
    · exact clear28
    · exact clear30
    · exact clear31
  · intro k h
    rcases h with rfl|rfl <;> decide +kernel
  · intro k h
    rcases h with rfl|rfl <;> decide +kernel

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScNeg
end
