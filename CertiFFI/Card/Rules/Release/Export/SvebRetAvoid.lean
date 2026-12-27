module

public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Rules.Release.Export.GcsCallsPT

/-!
# The rebuild avoid obligation at the return word (card v2, `hav` at RET)

`calls_of_retL`: a word whose forms call only `branchTargetException`, `gcsPop` (`ws = []`) or
`profile` (`ws = profileWs`) meets the per-call half of `FormAvoidsOkPL @scallPT userPcall`
over any `ls` that `profileWs` avoids (the GcsCallsPT userPcall adapters).
`formAvoidsOkPL_ret`: `hav` at such a word from per-word Boolean checks.
-/

open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (callOkUnder_scallPT hk_exc scallPT)
open IsaWitness.Release.Export.GcsCallsPT (gcsPopPT_user profilePT_user)
open IsaWitness.Release.Export.ProfileCallOk (profileWs)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL form_mem_filter writesOkL)
@[expose] public section

open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
open CertiFFI.Card.Rules.Release.Export.GcsCallsPT
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.GcsCallsPT
open IsaWitness.Release.Export.ProfileCallOk

set_option autoImplicit false

/-- `calls_of_btiL` extended to RET's `gcsPop` and `profile` calls. -/
theorem calls_of_retL {ls : List Loc} {w : BitVec 32}
    (hb : ((allForms.filter (matchesForm · w)).all fun f =>
      match IsaWitness.Release.Export.FormInventory.fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k =>
        decide (k = .branchTargetException) || decide (k = .gcsPop) ||
          decide (k = .profile)) = true)
    (hp : ∀ y ∈ profileWs, ∀ l ∈ ls, y.overlaps l = false) :
    ∀ d : DecodedForm IsaWitness.Release.Export.FormInventory.fullInventory,
      (classify IsaWitness.Release.Export.FormInventory.fullInventory w = some d ∨
        ∃ see, classifyAbove IsaWitness.Release.Export.FormInventory.fullInventory see w = some d) →
      ∀ k ∈ d.witness.effects.calls, ∃ ws, (CallFrames k ws ∨ CallOkUnder @scallPT userPcall k ws)
        ∧ ∀ y ∈ ws, ∀ l ∈ ls, y.overlaps l = false := by
  intro d hd k hk
  have hc := List.all_eq_true.1 hb d.form (form_mem_filter hd)
  rw [d.inInv] at hc
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc k hk with (e | e) | e <;> subst e
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl)
      (IsaWitness.Release.Export.ExcCallOk.excCallOk_bti _ _
        fun _ h => IsaWitness.Release.Export.ExcCallOk.excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)),
      by simp⟩
  · exact ⟨[], .inr gcsPopPT_user, by simp⟩
  · exact ⟨_, .inr profilePT_user, hp⟩

/-- **`hav` at a return word**: `formAvoidsOkPL_of_checkL` with `calls_of_retL`. -/
theorem formAvoidsOkPL_ret {ls : List Loc} {w : BitVec 32} (hw : writesOkL ls w = true)
    (hb : ((allForms.filter (matchesForm · w)).all fun f =>
      match IsaWitness.Release.Export.FormInventory.fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k =>
        decide (k = .branchTargetException) || decide (k = .gcsPop) ||
          decide (k = .profile)) = true)
    (hp : ∀ y ∈ profileWs, ∀ l ∈ ls, y.overlaps l = false) :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory ls w :=
  formAvoidsOkPL_of_checkL hw (calls_of_retL hb hp)

end CertiFFI.Card.Rules.Release.Export.SvebM1b
