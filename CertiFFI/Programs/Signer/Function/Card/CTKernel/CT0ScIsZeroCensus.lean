/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZero
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
public import CertiFFI.Card.Walk.Checks
public import CertiFFI.Card.Interrupt.FetchAt

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (calls_of_btiL formAvoidsOkPL_mem)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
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

theorem loadAvoid (k : Nat) (hk : k < 2) :
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ walkLocs) (CtScIsZero.words k) := by
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;>
    exact formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem regAvoid (k : Nat) (lo : 2 ≤ k) (hi : k < 7) :
    FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (walkLocs ++ g4Locs))
      (CtScIsZero.words k) := by
  have h : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    exact formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
end
