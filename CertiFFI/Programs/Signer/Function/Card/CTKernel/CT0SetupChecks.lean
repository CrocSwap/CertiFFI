/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroCert
public import CertiFFI.Card.Walk.CallFrames
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_mem)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (callOkUnder_scallPT hk_exc scallPT)
open IsaWitness.Release.Export.ExcCallOk (ExcCtx excCallOk_bti excCtx_of)
open IsaWitness.Release.Export.GcsCallsPT (gcsPopPT_user gcsPushPT_user profilePT_user)
open IsaWitness.Release.Export.ProfileCallOk (profileWs)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL form_mem_filter writesOkL)
open IsaWitness.Release.Export.Walk (candidates)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
open CertiFFI.Card.Walk CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open CycleKeepsUserOk CycleKeepsUserSplitPL CycleKeepsUserSplitPT S3RebuildCfg S3Rebuild SvebM1b
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.ProfileCallOk IsaWitness.Release.Export.MemReadCallOk
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.step_StepFacts

def regList := rebuildAvoid ++ (walkLocs ++ g4Locs)
def memList := rebuildAvoid ++ walkLocs

open IsaWitness.Release.Export.GcsCallsPT IsaWitness.Release.Export.ExcCallOk IsaWitness.Std.Mem.CallFootprintOk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff

private theorem profileSafe : ∀ y ∈ profileWs, ∀ l ∈ regList, y.overlaps l = false := by
  decide +kernel

private theorem memSafe : ∀ y ∈ memReadOkWrites15, ∀ l ∈ memList, y.overlaps l = false := by
  decide +kernel

def regCheck (w : BitVec 32) :=
  writesOkL regList w && ((candidates w).all fun f =>
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k =>
      decide (k = .branchTargetException) || decide (k = .gcsPush) ||
        decide (k = .gcsPop) || decide (k = .profile))

def memCheck (w : BitVec 32) :=
  writesOkL memList w && ((candidates w).all fun f =>
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k =>
      decide (k = .branchTargetException) || decide (k = .spAlignmentFault) ||
        decide (k = .read) || decide (k = .readP) || decide (k = .write) ||
        decide (k = .writeP) || decide (k = .writePO))

variable {ref w : BitVec 32}

theorem regAvoidOfCheck (h : regCheck ref = true) (eq : candidates w = candidates ref) :
    FormAvoidsOkPL @scallPT userPcall fullInventory regList w := by
  simp only [regCheck,Bool.and_eq_true] at h
  obtain ⟨hw,hc⟩ := h
  refine formAvoidsOkPL_of_checkL ?_ ?_
  · unfold writesOkL
    unfold candidates at eq
    rw [eq]
    exact hw
  intro d hd k hk
  have hf : d.form ∈ candidates ref := eq ▸ (show d.form ∈ candidates w from form_mem_filter hd)
  have calls := List.all_eq_true.mp hc d.form hf
  rw [d.inInv] at calls
  have ok := List.all_eq_true.mp calls k hk
  simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ((rfl|rfl)|rfl)|rfl
  · have ctx : ∀ s, userPcall s → ExcCtx s :=
      fun _ h => excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_bti _ _ ctx)), by simp⟩
  · exact ⟨[],.inr gcsPushPT_user,by simp⟩
  · exact ⟨[],.inr gcsPopPT_user,by simp⟩
  exact ⟨_,.inr profilePT_user,profileSafe⟩

theorem memAvoidOfCheck (h : memCheck ref = true) (eq : candidates w = candidates ref) :
    FormAvoidsOkPL @scallPT userPcall fullInventory memList w := by
  simp only [memCheck,Bool.and_eq_true] at h
  unfold candidates at eq
  refine formAvoidsOkPL_mem ?_ ?_ memSafe
  · unfold writesOkL
    rw [eq]
    exact h.1
  rw [eq]
  exact h.2

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
end
