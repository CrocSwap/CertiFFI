/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.CallFootprintOk.Ok15Debug
public import IsaWitness.ModelIface.Step.Export.MemReadOkCall
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUserOk

/-!
# M1a (P3b): `CallOkUnder` for `.read` and `.readP` at `memReadOkWrites15`

Packages the strict 19-location OK-path footprint (`memReadOkWrites15`) and the error-path
non-EL0 + non-SEE guarantees into `CallOkUnder S P .read memReadOkWrites15` and
`CallOkUnder S P .readP memReadOkWrites15` for any scope `S` (including `@scallPT` and
`@LandScopeQ357S`) and any precondition `P` implying `MemErrCtx`, specialized directly to
`P := userPcall` (`ExecFrame` in `userPcall` already entails `FEAT_TME = false`).

The `[StepFacts]` instance binder on `memRead_callOkUnder` / `memReadP_callOkUnder` is
discharged by `IsaWitness.Std.SveV1.stepSupplier` (as in the User Release files) and is not
an open premise.

Also proves kernel-checked (`decide +kernel`) disjointness of `memReadOkWrites15` from `cfgLocs`,
`avoidLocs`, and `translationControlLocs ++ [.bBitVec_64 .CPTR_EL3, .pstate .SS, .pstate .IL]`,
plus a non-vacuity witness for `MemErrCtx`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.MemReadCallOk
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Mem.CallFootprintOk
open IsaWitness.ModelIface.Step.Export.MemReadOkCall
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.ArchFacts
set_option autoImplicit false

section Main
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]

/-- `CallOkUnder S P .read memReadOkWrites15` for any call scope `S` and any precondition `P`
implying `MemErrCtx` (`[StepFacts]` is discharged by `IsaWitness.Std.SveV1.stepSupplier`). -/
theorem memRead_callOkUnder (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → MemErrCtx s) :
    CallOkUnder S P .read memReadOkWrites15 := by
  intro α c hk s _ hs
  have hm := hP s hs
  cases c with
  | mem mc =>
    cases mc with
    | read va sz acc =>
      refine ⟨fun v s' hok l hdisj => ?_, fun e s' herr => ⟨fun he => ?_, fun x hx => ?_⟩⟩
      · exact memRead_ok15_agree va sz acc s s' v hm.1.1 hm.1.2.1 hm.1.2.2 hok l hdisj
      · change ArmFull.Functions.Mem_read va sz acc s = .error e s' at herr
        subst he
        exact .inl (memRead_errEl va sz acc s s' hm herr)
      · change ArmFull.Functions.Mem_read va sz acc s = .error e s' at herr
        exact memRead_nonsee va sz acc s x s' (hx ▸ herr)
    | _ => cases hk
  | exc e => cases e <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

/-- `CallOkUnder S P .readP memReadOkWrites15` for any call scope `S` and any precondition `P`
implying `MemErrCtx` (`[StepFacts]` is discharged by `IsaWitness.Std.SveV1.stepSupplier`). -/
theorem memReadP_callOkUnder (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → MemErrCtx s) :
    CallOkUnder S P .readP memReadOkWrites15 := by
  intro α c hk s _ hs
  have hm := hP s hs
  cases c with
  | mem mc =>
    cases mc with
    | readP va sz acc ispair =>
      refine ⟨fun v s' hok l hdisj => ?_, fun e s' herr => ⟨fun he => ?_, fun x hx => ?_⟩⟩
      · exact memReadP_ok15_agree va sz acc ispair s s' v hm.1.1 hm.1.2.1 hm.1.2.2 hok l hdisj
      · change ArmFull.Functions.Mem_read__1 va sz acc ispair s = .error e s' at herr
        subst he
        exact .inl (memReadP_errEl va sz acc ispair s s' hm herr)
      · change ArmFull.Functions.Mem_read__1 va sz acc ispair s = .error e s' at herr
        exact memReadP_nonsee va sz acc ispair s x s' (hx ▸ herr)
    | _ => cases hk
  | exc e => cases e <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

omit hMF hSF in
/-- `userPcall` already entails `FEAT_TME = false` via `ExecFrame` (`CycleSynchronousEntryConfig`).
-/
theorem tme_of_userPcall (s : State) (h : userPcall s) : featureAt s.regs .FEAT_TME = false :=
  h.2.2.2.2.1.1.2.1

omit hSF in
/-- `userPcall` directly implies `MemErrCtx` (no extra hypothesis beyond `userPcall`). -/
theorem userPcall_memErrCtx (s : State) (hs : userPcall s) : MemErrCtx s := by
  have htme : featureAt s.regs .FEAT_TME = false := tme_of_userPcall s hs
  obtain ⟨hp, _, hOff, hUser, _, _, _⟩ := hs
  obtain ⟨wv, hw, hde, _, st⟩ := hOff.noHalt.edscr
  have ew : wv = edscrB s.regs :=
    answers_unique hw (IsaWitness.Std.Debug.edscr_answers s)
  have hhde : ArmFull.Functions._get_EDSCR_Type_HDE (edscrB s.regs) = 0#1 := ew ▸ hde
  have hhalt : haltedB s.regs = false := by
    unfold haltedB
    rcases st with st | st <;> (rw [← ew, st]; decide)
  exact ⟨hp.1, htme, hhalt, hhde, hUser.aarch64⟩

/-- `CallOkUnder S userPcall .read memReadOkWrites15` at any call scope `S`
(plugs directly into `cycleKeepsUserSplitPT` and `S3Rebuild`; `[StepFacts]` is discharged by
`IsaWitness.Std.SveV1.stepSupplier`). -/
theorem memRead_callOkUnder_userPcall (S : ∀ {α : Type}, State → Call α → Prop) :
    CallOkUnder S userPcall .read memReadOkWrites15 :=
  memRead_callOkUnder S userPcall userPcall_memErrCtx

/-- `CallOkUnder S userPcall .readP memReadOkWrites15` at any call scope `S`
(plugs directly into `cycleKeepsUserSplitPT` and `S3Rebuild`; `[StepFacts]` is discharged by
`IsaWitness.Std.SveV1.stepSupplier`). -/
theorem memReadP_callOkUnder_userPcall (S : ∀ {α : Type}, State → Call α → Prop) :
    CallOkUnder S userPcall .readP memReadOkWrites15 :=
  memReadP_callOkUnder S userPcall userPcall_memErrCtx

end Main

/-- Disjointness of `memReadOkWrites15` from `cfgLocs` (kernel-checked). -/
theorem memReadOkWrites15_avoids_cfgLocs :
    ∀ w ∈ memReadOkWrites15, ∀ l ∈ cfgLocs, w.overlaps l = false := by
  decide +kernel

/-- Disjointness of `memReadOkWrites15` from `avoidLocs` (kernel-checked). -/
theorem memReadOkWrites15_avoids_avoidLocs :
    ∀ w ∈ memReadOkWrites15, ∀ l ∈ avoidLocs, w.overlaps l = false := by
  decide +kernel

/-- Disjointness of `memReadOkWrites15` from the `S3Rebuild` `rebuildAvoid` extras
(`translationControlLocs ++ [.bBitVec_64 .CPTR_EL3, .pstate .SS, .pstate .IL]`, kernel-checked). -/
theorem memReadOkWrites15_avoids_rebuildExtra :
    ∀ w ∈ memReadOkWrites15,
      ∀ l ∈ translationControlLocs ++ [.bBitVec_64 .CPTR_EL3, .pstate .SS, .pstate .IL],
      w.overlaps l = false := by
  decide +kernel

/-- Non-vacuity witness: `MemErrCtx` is satisfiable. -/
theorem memErrCtx_nonempty : ∃ s : State, MemErrCtx s := by
  let r0 : ArmFull.Regs := default
  let r1 : ArmFull.Regs := { r0 with
    bank_Int := fun k => match k with
      | .NUM_BREAKPOINTS => 0
      | .NUM_WATCHPOINTS => 0
      | .«__num_ctx_breakpoints» => 0
      | _ => r0.bank_Int k
    bank_BitVec_32 := fun k => match k with
      | ._EDSCR => 0x00000002#32
      | _ => r0.bank_BitVec_32 k
    bank_BitVec_64 := fun k => match k with
      | .MDCCSR_EL0 => 0#64
      | _ => r0.bank_BitVec_64 k
    PSTATE := { r0.PSTATE with nRW := 0#1 }
    FeatureImpl := Vector.replicate 259 false }
  refine ⟨{ (default : State) with regs := r1 }, ?_⟩
  have htme : featureAt r1 .FEAT_TME = false := by decide
  refine ⟨⟨by decide, by decide, by decide⟩, htme, ?_, ?_, rfl⟩
  · unfold haltedB edscrB; decide
  · unfold edscrB; decide

end CertiFFI.Card.Rules.Release.Export.MemReadCallOk
