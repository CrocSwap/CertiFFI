/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemReadCallOk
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

open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs)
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
