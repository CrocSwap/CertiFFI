/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Lanes
public import IsaWitness.ModelIface.Decode.Export.SveV1.L.Drop
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
public import IsaWitness.ModelIface.Step.Export.SveV1.P.StoreIdle
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Error
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Gate
public import IsaWitness.Release.Export.SveV1.S.Reached
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Frames
public import IsaWitness.ModelIface.Arch.Export.SveV1.EntryBranch
public import IsaWitness.Release.Export.SveV1.L.Gate
public import IsaWitness.Release.Export.SveV1.L.Entry
public import IsaWitness.Release.Export.SveRegisterCuts
public import IsaWitness.Release.Export.UserSveFetch
public import IsaWitness.ModelIface.Step.Export.SveV1.L
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (byteDispatchRun storeFinishError)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception Leak IsaWitness.Chip IsaWitness.Chip.GB10
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Bytes

open Leak.TypedMem IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Std.SimdLength

open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.ModelIface.Step.SveV1

theorem storePathsBI {real : Type} [SailReal real] {x z : State} (a : St1bBi.Fields)
    (safe : a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false)
    (ready : Ready .st1bBi x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (err : (__DecodeExecute (real := real) .__A64 (St1bBi.encode a) : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z) :
    let s := {x with regs := Register.SEE.set DeltaKey.st1bBi.desc.see x.regs}
    let b := featureAt s.regs .FEAT_BTI
    (withVL fun _ => gate b (EodCases.eodW b (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z ∨
    ∃ u, u.regs = s.regs ∧ u.mem = x.mem ∧ CycleExecReady u ∧
      (St1bBi.finish a (lengthAt x.regs).toNat).run u =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      St1bBi.St1bBiFault a (lengthAt x.regs).toNat u z := by
  intro s b
  have raw := byteDispatchRun (real := real) _ st1bBiStep
    IsaWitness.Forms.Impl.Forms.Sve.St1bBi.body rfl a x ready matched ram mem inv false
    (St1bBi.finish a) (fun _ => rfl) (by
      intro _ u back memory state ex t bad
      apply storeFinishError (St1bBi.encode a) true (by simp) u back memory state ex t
      simp only [storeFinish, ite_true, St1bBi.field_size, St1bBi.field_imm4,
        St1bBi.field_pg, St1bBi.field_rn, St1bBi.field_zt]
      exact bad)
  have seen : CycleExecReady s :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready DeltaKey.st1bBi.desc.see inv.1.1.1
  have chip : MatchesChipFull gb10 s.regs := matched
  have cfg : ReadyBtiStep.ExecutionConfig s.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  apply Classical.or_iff_not_imp_right.mpr
  intro avoid
  refine lengthDropBI (St1bBi.finish a) b s z _ cfg (gb10_sve chip) (gb10_noSME chip)
    ?_ (raw.symm.trans err)
  intro u same fail
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.1 seen
  rcases storeSafe a (lengthAt x.regs).toNat safe ram mem inv same.1 same.2.1 with
    ⟨_, ok, _⟩ | ⟨_, bad, trace⟩
  · cases ok.symm.trans fail
  · cases bad.symm.trans fail
    exact avoid ⟨u, same.1, same.2.1, live, bad, trace⟩

end CertiFFI.Card.Rules.Std.SveV1
