/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsCanonical
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
public import CertiFFI.Card.Walk.Checks
public import CertiFFI.Card.Interrupt.FetchAt

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (calls_of_btiL formAvoidsOkPL_mem)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
set_option autoImplicit false
open CycleKeepsUserOk CycleKeepsUserSplitPL CycleKeepsUserSplitPT S3RebuildCfg S3Rebuild SvebM1b
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem loadAvoid (k : Nat) (hk : k = 1 ∨ k = 15) :
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ walkLocs) (CtScIsCanonical.words k) := by
  have h := hk
  rcases h with rfl | rfl <;>
    exact formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Clear (k : Nat) : Prop :=
  FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (walkLocs ++ g4Locs))
    (CtScIsCanonical.words k)

private theorem clear0 : Clear 0 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear2 : Clear 2 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear3 : Clear 3 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear4 : Clear 4 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear5 : Clear 5 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear6 : Clear 6 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear7 : Clear 7 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear8 : Clear 8 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear9 : Clear 9 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear10 : Clear 10 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear11 : Clear 11 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear12 : Clear 12 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear13 : Clear 13 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear14 : Clear 14 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear16 : Clear 16 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear17 : Clear 17 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear18 : Clear 18 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear19 : Clear 19 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear20 : Clear 20 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear21 : Clear 21 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear22 : Clear 22 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear23 : Clear 23 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear24 : Clear 24 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear25 : Clear 25 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear26 : Clear 26 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear27 : Clear 27 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem regAvoid (k : Nat) (hk : k < 28) (a : k ≠ 1) (b : k ≠ 15) :
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (walkLocs ++ g4Locs))
      (CtScIsCanonical.words k) := by
  have h : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact clear16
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

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsCanonical
end
