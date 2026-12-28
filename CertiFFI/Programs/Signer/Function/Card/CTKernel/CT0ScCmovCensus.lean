/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScCmov
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
public import CertiFFI.Card.Walk.Checks
public import CertiFFI.Card.Interrupt.FetchAt

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (calls_of_btiL formAvoidsOkPL_mem)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmov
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

private def memClear (k : Nat) : Prop :=
  FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ walkLocs)
    (CtScCmov.words k)

private theorem clear0 : memClear 0 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear2 : memClear 2 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear5 : memClear 5 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear11 : memClear 11 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear13 : memClear 13 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear20 : memClear 20 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem memAvoid (k : Nat) (h : k = 0 ∨ k = 2 ∨ k = 5 ∨ k = 11 ∨ k = 13 ∨ k = 20) :
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ walkLocs)
      (CtScCmov.words k) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact clear0
  · exact clear2
  · exact clear5
  · exact clear11
  · exact clear13
  · exact clear20

private def regClear (k : Nat) : Prop :=
  FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (walkLocs ++ g4Locs))
    (CtScCmov.words k)

private theorem clear1 : regClear 1 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear3 : regClear 3 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear4 : regClear 4 :=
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

private theorem clear12 : regClear 12 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear14 : regClear 14 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear15 : regClear 15 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear16 : regClear 16 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear17 : regClear 17 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear18 : regClear 18 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear19 : regClear 19 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem regAvoid (k : Nat) (h : k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19) :
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (walkLocs ++ g4Locs))
      (CtScCmov.words k) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact clear1
  · exact clear3
  · exact clear4
  · exact clear6
  · exact clear7
  · exact clear8
  · exact clear9
  · exact clear10
  · exact clear12
  · exact clear14
  · exact clear15
  · exact clear16
  · exact clear17
  · exact clear18
  · exact clear19

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmov
end
