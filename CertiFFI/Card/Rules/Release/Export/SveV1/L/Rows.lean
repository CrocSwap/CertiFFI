/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.L.Rows
public import IsaWitness.Release.Export.SveV1.L.Cycle
public import IsaWitness.Release.Export.SveV1.L.Distinct
public import IsaWitness.Release.Export.SveCycleTrace
public import IsaWitness.Release.Export.SveV1.V.Retire
public import IsaWitness.Release.Export.SveV1.V.Fetch
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import IsaWitness.Release.Export.SveV1.L.Exit
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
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

open IsaWitness.Std.SveV1 (loadRowsBI sveCycleTraceFacts)
@[expose] public noncomputable section
open IsaWitness.Std.SveV1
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

open Leak.TypedMem IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open Exception.SvcDecode Bytes
variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

theorem loadFaultBoundBI {f : State} {drawn : __InstrEnc × BitVec 32} {ex : exception}
    (start : TransferStart (loadKey true) s w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (reach : ReachExec s f x drawn w)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z) :
    (dataVATraceV3 (eventDelta s t)).length ≤ 15 := by
  have ne : t.regs.PSTATE.EL ≠ EL0 := by
    intro user
    obtain ⟨_, _, _, _, _, _, _, reached, ran, _⟩ :=
      sveCycleTraceFacts.retire real start ok user
    rw [sameExecInput reach reached] at bad
    cases ran.symm.trans bad
  have bound := (loadRowsBI start ok).2.2.2.2.2.2.1 ne
  omega

theorem loadAddressesBI (start : TransferStart (loadKey true) s w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (a : Ld1bBi.Fields) (eq : Ld1bBi.encode a = w) :
    let rows := dataVATraceV3 (eventDelta s t)
    let n := (lengthAt s.regs).toNat / 8
    let m := pValue (Ld1bBi.pg a) n s.regs
    let addr := Ld1bBi.address a.imm4.toInt n (base a.rn s.regs)
    let row := fun i : Nat => (some (addr i).toNat, 1, false)
    (∀ r ∈ rows, ∃ i : Nat, i < n ∧ Mask.active m 8 i = true ∧ r = row i) ∧
    (t.regs.PSTATE.EL = EL0 →
      rows = ((List.range' 0 n).filter fun i : Nat => Mask.active m 8 i).map row) := by
  subst w
  intro rows n m addr row
  obtain ⟨_, _, _, _, _, _, _, active, full⟩ := loadRowsBI start ok
  let p := planOf s (Ld1bBi.encode a) false true
  have va (i : Nat) : addr i = p.va i := by
    have h := loadPlanBi s (Ld1bBi.encode a) i
    rw [Ld1bBi.field_imm4, Ld1bBi.field_rn] at h
    exact h
  have lanes : ((List.range' 0 n).filter fun i : Nat => Mask.active m 8 i) = p.lanes := by
    have h := loadPlanLanes s (Ld1bBi.encode a) true
    dsimp only at h
    have checked : Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8) = n :=
      storeCheckedDiv _ 8
    rw [checked] at h
    simp only [Ld1bBi.field_pg] at h
    exact h
  constructor
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := active r hr
    rw [← lanes] at hi
    obtain ⟨mem, test⟩ := List.mem_filter.mp hi
    refine ⟨i, ?_, test, ?_⟩
    · simp [List.mem_range'] at mem
      exact mem
    · unfold row
      rw [va]
  · intro user
    unfold rows
    rw [(full user).2, lanes, BytePlan.rows]
    apply congrArg (fun f => p.lanes.map f)
    funext i
    unfold row
    rw [va]

end CertiFFI.Card.Rules.Std.SveV1
