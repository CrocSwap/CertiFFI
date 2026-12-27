module

public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Rules.Release.Export.MemReadCallOk
public import IsaWitness.Release.Export.MemWriteCallOk

/-!
# The rebuild + BTYPE-carry avoid obligation at load words (card v2, `hav` at LDP)

`calls_of_memL`: a word whose forms call only `branchTargetException`, `spAlignmentFault`, the
reads (`read`, `readP`) or the writes (`write`, `writeP`, `writePO`) meets the per-call half of
`FormAvoidsOkPL @scallPT userPcall` over any `ls` that `memReadOkWrites15` avoids. The memory
calls use launch-1's `MemReadCallOk` / `MemWriteCallOk` userPcall adapters (one footprint).
-/

open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (callOkUnder_scallPT hk_exc scallPT)
open IsaWitness.Release.Export.MemReadCallOk (memReadP_callOkUnder_userPcall memRead_callOkUnder_userPcall)
open IsaWitness.Release.Export.MemWriteCallOk (memWritePO_callOkUnder_userPcall memWriteP_callOkUnder_userPcall memWrite_callOkUnder_userPcall)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL form_mem_filter writesOkL)
@[expose] public section

open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
open CertiFFI.Card.Rules.Release.Export.MemReadCallOk
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.MemReadCallOk
open IsaWitness.Release.Export.MemWriteCallOk
open IsaWitness.Std.Mem.CallFootprintOk

set_option autoImplicit false

/-- `calls_of_btiL` extended to the SP-alignment check (`ws = []`) and the two read calls
and the three write calls (`ws = memReadOkWrites15`). -/
theorem calls_of_memL [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    {ls : List Loc} {w : BitVec 32}
    (hb : ((allForms.filter (matchesForm · w)).all fun f =>
      match IsaWitness.Release.Export.FormInventory.fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k =>
        decide (k = .branchTargetException) || decide (k = .spAlignmentFault) ||
          decide (k = .read) || decide (k = .readP) || decide (k = .write) ||
          decide (k = .writeP) || decide (k = .writePO)) = true)
    (hr : ∀ y ∈ memReadOkWrites15, ∀ l ∈ ls, y.overlaps l = false) :
    ∀ d : DecodedForm IsaWitness.Release.Export.FormInventory.fullInventory,
      (classify IsaWitness.Release.Export.FormInventory.fullInventory w = some d ∨
        ∃ see, classifyAbove IsaWitness.Release.Export.FormInventory.fullInventory see w = some d) →
      ∀ k ∈ d.witness.effects.calls, ∃ ws, (CallFrames k ws ∨ CallOkUnder @scallPT userPcall k ws)
        ∧ ∀ y ∈ ws, ∀ l ∈ ls, y.overlaps l = false := by
  intro d hd k hk
  have hc := List.all_eq_true.1 hb d.form (form_mem_filter hd)
  rw [d.inInv] at hc
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc k hk with (((((e | e) | e) | e) | e) | e) | e <;> subst e
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl)
      (IsaWitness.Release.Export.ExcCallOk.excCallOk_bti _ _
        fun _ h => IsaWitness.Release.Export.ExcCallOk.excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)),
      by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl)
      (IsaWitness.Release.Export.ExcCallOk.excCallOk_spAlign _ _
        fun _ h => IsaWitness.Release.Export.ExcCallOk.excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)),
      by simp⟩
  · exact ⟨_, .inr (memRead_callOkUnder_userPcall _), hr⟩
  · exact ⟨_, .inr (memReadP_callOkUnder_userPcall _), hr⟩
  · exact ⟨_, .inr (memWrite_callOkUnder_userPcall _), hr⟩
  · exact ⟨_, .inr (memWriteP_callOkUnder_userPcall _), hr⟩
  · exact ⟨_, .inr (memWritePO_callOkUnder_userPcall _), hr⟩

/-- **`hav` at a load/store word**: both checks decided per word (`formAvoidsOkPL_of_checkL`,
`calls_of_memL`). -/
theorem formAvoidsOkPL_mem [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] {ls : List Loc} {w : BitVec 32}
    (hw : writesOkL ls w = true)
    (hb : ((allForms.filter (matchesForm · w)).all fun f =>
      match IsaWitness.Release.Export.FormInventory.fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k =>
        decide (k = .branchTargetException) || decide (k = .spAlignmentFault) ||
          decide (k = .read) || decide (k = .readP) || decide (k = .write) ||
          decide (k = .writeP) || decide (k = .writePO)) = true)
    (hr : ∀ y ∈ memReadOkWrites15, ∀ l ∈ ls, y.overlaps l = false) :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory ls w :=
  formAvoidsOkPL_of_checkL hw (calls_of_memL hb hr)

end CertiFFI.Card.Rules.Release.Export.SvebM1b
