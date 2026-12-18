/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Retired
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Gate
public import CertiFFI.Card.Rules.Release.Export.SveV1.B.Dispatch
public import IsaWitness.Release.Export.SveV1.B
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FinishControl
public import CertiFFI.Card.Execution.Release.Export.SveSp
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Exit
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
public import IsaWitness.Release.Export.SveV1.L.Entry
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCuts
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

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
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

open Leak.TypedMem
open IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

theorem loadDispatchBI {real : Type} [SailReal real] {x : State} {w : BitVec 32}
    (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ready : Ready .ld1bBi x) (hit : w &&& (loadKey true).desc.mask = (loadKey true).desc.value) :
    let s := {x with regs := Register.SEE.set (loadKey true).desc.see x.regs}
    let result := (__DecodeExecute (real := real) .__A64 w : SailM Unit) x
    ByteStopL s result ∨ (false = false ∧ ∃ u, GateFrame s u ∧
      result = (loadFinish w true (lengthAt u.regs).toNat).run u) := by
  obtain ⟨a, rfl⟩ := Ld1bBi.encode_onto w hit
  refine byteDispatchBy _ ld1bBiStep IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.body rfl
    a x ready matched ram mem inv false (loadFinish (Ld1bBi.encode a) true) ?_ ?_
    ByteStopL (byteGateL _ false)
  · intro b
    simp only [loadFinish, ite_true, Ld1bBi.field_imm4, Ld1bBi.field_pg,
      Ld1bBi.field_rn, Ld1bBi.field_zt]
    rfl
  · intro _ u backed memory state e t bad
    rcases loadControlBI (Ld1bBi.encode a) backed memory state with
      ⟨v, ok, _⟩ | ⟨v, err⟩
    · rw [ok] at bad
      cases bad
    · rw [err] at bad
      cases bad
      rfl

end CertiFFI.Card.Rules.Std.SveV1
