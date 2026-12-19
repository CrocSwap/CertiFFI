/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.CallFootprintOk.MemWriteOk15
public import IsaWitness.ModelIface.Step.Export.MemWriteOkCall
public import CertiFFI.Card.Rules.Release.Export.MemReadCallOk

/-!
# `Release.Export.MemWriteCallOk`: `CallOkUnder` for `.write`, `.writeP`, `.writePO`

Packages the strict 19-location OK-path footprint (`memReadOkWrites15`, identical to
`MemReadCallOk` and already kernel-checked disjoint from `cfgLocs`, `avoidLocs`, and
`rebuildAvoid`) and the error-path non-EL0 + non-SEE guarantees into `CallOkUnder S P k
memReadOkWrites15` for `k ∈ {.write, .writeP, .writePO}`, any scope `S` (including `@scallPT`),
and any precondition `P` implying `MemErrCtx`, specialized directly to `P := userPcall`.

The `[StepFacts]` instance binder is discharged by `IsaWitness.Std.SveV1.stepSupplier` and is
not an open premise.
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.MemWriteCallOk
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Mem.CallFootprintOk
open IsaWitness.ModelIface.Step.Export.MemReadOkCall
open IsaWitness.ModelIface.Step.Export.MemWriteOkCall
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.MemReadCallOk
set_option autoImplicit false

section Main
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]

/-- `CallOkUnder S P .write memReadOkWrites15` for any call scope `S` and any precondition `P`
implying `MemErrCtx`. -/
theorem memWrite_callOkUnder (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → MemErrCtx s) :
    CallOkUnder S P .write memReadOkWrites15 := by
  intro α c hk s _ hs
  have hm := hP s hs
  cases c with
  | mem mc =>
    cases mc with
    | write va sz acc v =>
      refine ⟨fun u s' hok l hdisj => ?_, fun e s' herr => ⟨fun he => ?_, fun x hx => ?_⟩⟩
      · exact memWrite_ok15_agree va sz acc v s s' u hm.1.1 hm.1.2.1 hm.1.2.2 hok l hdisj
      · change ArmFull.Functions.Mem_set va sz acc v s = .error e s' at herr
        subst he
        exact .inl (memWrite_errEl va sz acc v s s' hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2 herr)
      · change ArmFull.Functions.Mem_set va sz acc v s = .error e s' at herr
        exact memWrite_nonsee va sz acc v s x s' (hx ▸ herr)
    | _ => cases hk
  | exc e => cases e <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

/-- `CallOkUnder S P .writeP memReadOkWrites15` for any call scope `S` and any precondition `P`
implying `MemErrCtx`. -/
theorem memWriteP_callOkUnder (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → MemErrCtx s) :
    CallOkUnder S P .writeP memReadOkWrites15 := by
  intro α c hk s _ hs
  have hm := hP s hs
  cases c with
  | mem mc =>
    cases mc with
    | writeP va sz acc ispair v =>
      refine ⟨fun u s' hok l hdisj => ?_, fun e s' herr => ⟨fun he => ?_, fun x hx => ?_⟩⟩
      · exact memWriteP_ok15_agree va sz acc ispair v s s' u hm.1.1 hm.1.2.1 hm.1.2.2 hok l hdisj
      · change ArmFull.Functions.Mem_set__1 va sz acc ispair v s = .error e s' at herr
        subst he
        exact .inl (memWriteP_errEl va sz acc ispair v s s'
          hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2 herr)
      · change ArmFull.Functions.Mem_set__1 va sz acc ispair v s = .error e s' at herr
        exact memWriteP_nonsee va sz acc ispair v s x s' (hx ▸ herr)
    | _ => cases hk
  | exc e => cases e <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

/-- `CallOkUnder S P .writePO memReadOkWrites15` for any call scope `S` and any precondition `P`
implying `MemErrCtx`. -/
theorem memWritePO_callOkUnder (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → MemErrCtx s) :
    CallOkUnder S P .writePO memReadOkWrites15 := by
  intro α c hk s _ hs
  have hm := hP s hs
  cases c with
  | mem mc =>
    cases mc with
    | writePO va sz acc ispair hi v =>
      refine ⟨fun u s' hok l hdisj => ?_, fun e s' herr => ⟨fun he => ?_, fun x hx => ?_⟩⟩
      · exact memWritePO_ok15_agree va sz acc ispair hi v s s' u hm.1.1 hm.1.2.1 hm.1.2.2
          hok l hdisj
      · change ArmFull.Functions.Mem_set__2 va sz acc ispair hi v s = .error e s' at herr
        subst he
        exact .inl (memWritePO_errEl va sz acc ispair hi v s s'
          hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2 herr)
      · change ArmFull.Functions.Mem_set__2 va sz acc ispair hi v s = .error e s' at herr
        exact memWritePO_nonsee va sz acc ispair hi v s x s' (hx ▸ herr)
    | _ => cases hk
  | exc e => cases e <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

/-- `CallOkUnder S userPcall .write memReadOkWrites15` at any call scope `S`
(plugs directly into `FormAvoidsOkPL`, `cycleKeepsUserSplitPT`, and `S3Rebuild`). -/
theorem memWrite_callOkUnder_userPcall (S : ∀ {α : Type}, State → Call α → Prop) :
    CallOkUnder S userPcall .write memReadOkWrites15 :=
  memWrite_callOkUnder S userPcall userPcall_memErrCtx

/-- `CallOkUnder S userPcall .writeP memReadOkWrites15` at any call scope `S`
(plugs directly into `FormAvoidsOkPL`, `cycleKeepsUserSplitPT`, and `S3Rebuild`). -/
theorem memWriteP_callOkUnder_userPcall (S : ∀ {α : Type}, State → Call α → Prop) :
    CallOkUnder S userPcall .writeP memReadOkWrites15 :=
  memWriteP_callOkUnder S userPcall userPcall_memErrCtx

/-- `CallOkUnder S userPcall .writePO memReadOkWrites15` at any call scope `S`
(plugs directly into `FormAvoidsOkPL`, `cycleKeepsUserSplitPT`, and `S3Rebuild`). -/
theorem memWritePO_callOkUnder_userPcall (S : ∀ {α : Type}, State → Call α → Prop) :
    CallOkUnder S userPcall .writePO memReadOkWrites15 :=
  memWritePO_callOkUnder S userPcall userPcall_memErrCtx

end Main
end CertiFFI.Card.Rules.Release.Export.MemWriteCallOk
