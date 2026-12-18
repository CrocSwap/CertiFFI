/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Rules.Release.Export.SvebRetAvoid
public import CertiFFI.Card.Rules.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SveV1.Step
/-!
# IsaWitness.Release.Export.D2049.SvebKit5: D2049 joint witnesses (Doug D2189), batch 5

The per-word call filters, at concrete words over the full inventory: `RET` (`0xd65f03c0`),
`LDR X0, [X1]` (`0xf9400020`) and `ADD X0, X1, X2` (`0x8b020020`), with an empty
location list. The Boolean checks and the classification are decided by the kernel.
-/
@[expose] public section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.ProfileCallOk
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit5
set_option autoImplicit false
set_option linter.unusedVariables false
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.FormInventory (fullInventory)

abbrev ret : BitVec 32 := 0xd65f03c0#32
abbrev ldr : BitVec 32 := 0xf9400020#32
abbrev add : BitVec 32 := 0x8b020020#32

theorem ret_cls : (classify fullInventory ret).isSome = true := by decide +kernel
theorem ldr_cls : (classify fullInventory ldr).isSome = true := by decide +kernel
theorem add_cls : (classify fullInventory add).isSome = true := by decide +kernel

theorem ret_calls :
    (((classify fullInventory ret).get ret_cls).witness.effects.calls.isEmpty) = false := by
  decide +kernel
theorem ldr_calls :
    (((classify fullInventory ldr).get ldr_cls).witness.effects.calls.isEmpty) = false := by
  decide +kernel
theorem add_calls :
    (((classify fullInventory add).get add_cls).witness.effects.calls.isEmpty) = false := by
  decide +kernel

theorem ret_hb : ((List.filter (fun x => matchesForm x ret) allForms).all fun f =>
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k =>
        decide (k = CallKind.branchTargetException) || decide (k = CallKind.gcsPop) ||
          decide (k = CallKind.profile)) = true := by decide +kernel

theorem ldr_hb : ((List.filter (fun x => matchesForm x ldr) allForms).all fun f =>
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k =>
        decide (k = CallKind.branchTargetException) || decide (k = CallKind.spAlignmentFault) ||
          decide (k = CallKind.read) || decide (k = CallKind.readP) ||
            decide (k = CallKind.write) || decide (k = CallKind.writeP) ||
              decide (k = CallKind.writePO)) = true := by
  decide +kernel

theorem add_hb : ((List.filter (fun x => matchesForm x add) allForms).all fun f =>
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k =>
        decide (k = CallKind.branchTargetException)) = true := by
  decide +kernel

theorem ret_w : CertiFFI.Card.Rules.Release.Export.SvebM1b.writesOkL [] ret = true := by decide +kernel
theorem ldr_w : CertiFFI.Card.Rules.Release.Export.SvebM1b.writesOkL [] ldr = true := by decide +kernel

theorem ret_d : ∃ d : DecodedForm fullInventory,
    (classify fullInventory ret = some d ∨ ∃ see, classifyAbove fullInventory see ret = some d) ∧
      ∃ k, k ∈ d.witness.effects.calls := by
  refine ⟨(classify fullInventory ret).get ret_cls, .inl (Option.some_get ret_cls).symm, ?_⟩
  have hc := ret_calls
  revert hc
  cases ((classify fullInventory ret).get ret_cls).witness.effects.calls with
  | nil => intro hc; cases hc
  | cons k _ => intro _; exact ⟨k, List.mem_cons_self⟩

theorem ldr_d : ∃ d : DecodedForm fullInventory,
    (classify fullInventory ldr = some d ∨ ∃ see, classifyAbove fullInventory see ldr = some d) ∧
      ∃ k, k ∈ d.witness.effects.calls := by
  refine ⟨(classify fullInventory ldr).get ldr_cls, .inl (Option.some_get ldr_cls).symm, ?_⟩
  have hc := ldr_calls
  revert hc
  cases ((classify fullInventory ldr).get ldr_cls).witness.effects.calls with
  | nil => intro hc; cases hc
  | cons k _ => intro _; exact ⟨k, List.mem_cons_self⟩

theorem add_d : ∃ d : DecodedForm fullInventory,
    (classify fullInventory add = some d ∨ ∃ see, classifyAbove fullInventory see add = some d) ∧
      ∃ k, k ∈ d.witness.effects.calls := by
  refine ⟨(classify fullInventory add).get add_cls, .inl (Option.some_get add_cls).symm, ?_⟩
  have hc := add_calls
  revert hc
  cases ((classify fullInventory add).get add_cls).witness.effects.calls with
  | nil => intro hc; cases hc
  | cons k _ => intro _; exact ⟨k, List.mem_cons_self⟩

theorem w_form_mem_filter : ∃ (w : BitVec 32) (d : DecodedForm fullInventory),
    classify fullInventory w = some d ∨ ∃ see, classifyAbove fullInventory see w = some d :=
  ⟨ret, _, .inl (Option.some_get ret_cls).symm⟩

theorem w_formAvoidsOkPL_ret : ∃ (ls : List Loc) (w : BitVec 32),
    CertiFFI.Card.Rules.Release.Export.SvebM1b.writesOkL ls w = true ∧
    ((List.filter (fun x => matchesForm x w) allForms).all fun f =>
      match fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k =>
          decide (k = CallKind.branchTargetException) || decide (k = CallKind.gcsPop) ||
            decide (k = CallKind.profile)) = true ∧
    ∀ (y : Loc), y ∈ CertiFFI.Card.Rules.Release.Export.ProfileCallOk.profileWs → ∀ (l : Loc), l ∈ ls →
      y.overlaps l = false :=
  ⟨[], ret, ret_w, ret_hb, (fun _ _ _ h => nomatch h)⟩

theorem w_calls_of_retL : ∃ (ls : List Loc) (w : BitVec 32),
    ((List.filter (fun x => matchesForm x w) allForms).all fun f =>
      match fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k =>
          decide (k = CallKind.branchTargetException) || decide (k = CallKind.gcsPop) ||
            decide (k = CallKind.profile)) = true ∧
    (∀ (y : Loc), y ∈ CertiFFI.Card.Rules.Release.Export.ProfileCallOk.profileWs → ∀ (l : Loc), l ∈ ls →
      y.overlaps l = false) ∧
    ∃ d : DecodedForm fullInventory,
      (classify fullInventory w = some d ∨ ∃ see, classifyAbove fullInventory see w = some d) ∧
        ∃ k, k ∈ d.witness.effects.calls :=
  ⟨[], ret, ret_hb, (fun _ _ _ h => nomatch h), ret_d⟩

theorem w_calls_of_btiL : ∃ (_ : List Loc) (w : BitVec 32),
    ((List.filter (fun x => matchesForm x w) allForms).all fun f =>
      match fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k => decide (k = CallKind.branchTargetException)) = true ∧
    ∃ d : DecodedForm fullInventory,
      (classify fullInventory w = some d ∨ ∃ see, classifyAbove fullInventory see w = some d) ∧
        ∃ k, k ∈ d.witness.effects.calls :=
  ⟨[], add, add_hb, add_d⟩

theorem w_formAvoidsOkPL_of_checkL : ∃ (ls : List Loc) (w : BitVec 32),
    CertiFFI.Card.Rules.Release.Export.SvebM1b.writesOkL ls w = true ∧
    ∀ d : DecodedForm fullInventory,
      (classify fullInventory w = some d ∨ ∃ see, classifyAbove fullInventory see w = some d) →
      ∀ k : CallKind, k ∈ d.witness.effects.calls →
        ∃ ws, (CallFrames k ws ∨
            CallOkUnder (@CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT.scallPT)
              CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL.userPcall k ws) ∧
          ∀ y : Loc, y ∈ ws → ∀ l : Loc, l ∈ ls → y.overlaps l = false :=
  ⟨[], ret, ret_w,
    CertiFFI.Card.Rules.Release.Export.SvebM1b.calls_of_retL ret_hb (fun _ _ _ h => nomatch h)⟩

theorem w_formAvoidsOkPL_append_left : ∃ (S : ∀ {α : Type}, State → Call α → Prop)
    (P : State → Prop) (inv : InventoryWitnesses) (ls ls' : List Loc) (w : BitVec 32),
    FormAvoidsOkPL (fun {α} => S) P inv (ls ++ ls') w :=
  ⟨@CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT.scallPT,
    CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL.userPcall, fullInventory, [], [], ret,
    CertiFFI.Card.Rules.Release.Export.SvebM1b.formAvoidsOkPL_ret ret_w ret_hb (fun _ _ _ h => nomatch h)⟩

theorem w_formAvoidsOkPL_mem : IsaWitness.ModelIface.ModelFacts.ForArch ∧
    IsaWitness.ModelIface.Step.StepFacts ∧
    ∃ (ls : List Loc) (w : BitVec 32),
    CertiFFI.Card.Rules.Release.Export.SvebM1b.writesOkL ls w = true ∧
    ((List.filter (fun x => matchesForm x w) allForms).all fun f =>
      match fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k =>
          decide (k = CallKind.branchTargetException) || decide (k = CallKind.spAlignmentFault) ||
            decide (k = CallKind.read) || decide (k = CallKind.readP) ||
              decide (k = CallKind.write) || decide (k = CallKind.writeP) ||
                decide (k = CallKind.writePO)) = true ∧
    ∀ (y : Loc), y ∈ Mem.CallFootprintOk.memReadOkWrites15 → ∀ (l : Loc), l ∈ ls →
      y.overlaps l = false :=
  ⟨IsaWitness.Std.SveV1.stepSupplier.ModelFacts_ForArch, IsaWitness.Std.SveV1.stepSupplier,
    [], ldr, ldr_w, ldr_hb, (fun _ _ _ h => nomatch h)⟩

theorem w_calls_of_memL : IsaWitness.ModelIface.ModelFacts.ForArch ∧
    IsaWitness.ModelIface.Step.StepFacts ∧
    ∃ (ls : List Loc) (w : BitVec 32),
    ((List.filter (fun x => matchesForm x w) allForms).all fun f =>
      match fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k =>
          decide (k = CallKind.branchTargetException) || decide (k = CallKind.spAlignmentFault) ||
            decide (k = CallKind.read) || decide (k = CallKind.readP) ||
              decide (k = CallKind.write) || decide (k = CallKind.writeP) ||
                decide (k = CallKind.writePO)) = true ∧
    (∀ (y : Loc), y ∈ Mem.CallFootprintOk.memReadOkWrites15 → ∀ (l : Loc), l ∈ ls →
      y.overlaps l = false) ∧
    ∃ d : DecodedForm fullInventory,
      (classify fullInventory w = some d ∨ ∃ see, classifyAbove fullInventory see w = some d) ∧
        ∃ k, k ∈ d.witness.effects.calls :=
  ⟨IsaWitness.Std.SveV1.stepSupplier.ModelFacts_ForArch, IsaWitness.Std.SveV1.stepSupplier,
    [], ldr, ldr_hb, (fun _ _ _ h => nomatch h), ldr_d⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit5
