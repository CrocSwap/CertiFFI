/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Cycle
public import IsaWitness.Release.Export.SveV1.L.Distinct
public import CertiFFI.Card.Execution.Release.Export.SveCycleTrace
public import IsaWitness.Release.Export.SveV1.V.Retire
public import IsaWitness.Release.Export.SveV1.V.Fetch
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

@[expose] public noncomputable section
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

open Leak.TypedMem IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open Exception.SvcDecode Bytes
variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

theorem loadRowsBI (start : TransferStart (loadKey true) s w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let p := planOf s w false true
    let rows := dataVATraceV3 (eventDelta s t)
    EventsPrefix s t ∧ rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
    (∀ va : Nat, (rows.map Prod.fst).count (some va) ≤ 1) ∧
    (∀ row, rows.count row ≤ 1) ∧ rows.length ≤ 16 ∧
    (t.regs.PSTATE.EL ≠ EL0 → rows.length < 16) ∧
    (∀ row ∈ rows, ∃ i ∈ p.lanes, row = (some (p.va i).toNat, 1, false)) ∧
    (t.regs.PSTATE.EL = EL0 → cycleA64Word s = some w ∧ rows = p.rows false p.lanes) := by
  intro p rows
  have vl : p.vlBits = 128 := congrArg Int.toNat (matchedLength start.matched)
  obtain ⟨path, word⟩ := loadCycleBI start ok
  have obs : Observed dataVATraceV3 s t p false p.lanes ∨
      TransferFault dataVATraceV3 s t p false :=
    path.imp (fun h => h.2.1) (fun h => h.1)
  obtain ⟨js, ⟨tail, eq⟩, bound, log⟩ := transferRows start rfl obs
  have all : p.lanes.Nodup := List.nodup_range.filter _
  rw [eq] at all
  have unique := (List.prefix_append js tail).sublist.nodup all
  have sub (i) (hi : i ∈ js) : i ∈ p.lanes := by rw [eq]; simp [hi]
  obtain ⟨distinct, vas⟩ := loadDistinct vl sub unique
  have hr : rows = p.rows false js := log
  have pref : EventsPrefix s t := by
    rcases obs with ⟨δ, h, _⟩ | ⟨δ, h, _⟩ | ⟨_, _, _, _, δ, h, _⟩ <;> exact ⟨δ, h⟩
  have short (above : t.regs.PSTATE.EL ≠ EL0) : rows.length < 16 :=
    ((loadTraceFactsBI.failed real start ok above).count vl).1
  have full (user : t.regs.PSTATE.EL = EL0) :
      cycleA64Word s = some w ∧ rows = p.rows false p.lanes := by
    obtain ⟨seen, ⟨δ, log, h⟩, _⟩ := loadFactsBI.retired real start ok user
    exact ⟨seen, by unfold rows; rw [eventDelta_of_append log]; exact h⟩
  refine ⟨pref, ?_, ?_, ?_, ?_, ?_, short, ?_, full⟩
  · rw [hr]; exact distinct
  · rw [hr]; exact vas
  · rw [hr]; exact fun _ => loadRowCount vas _
  · rw [hr]; exact loadRowCount distinct
  · rw [hr, BytePlan.rows, List.length_map]; exact bound
  · rw [hr]
    intro row h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact ⟨i, sub i hi, rfl⟩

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
