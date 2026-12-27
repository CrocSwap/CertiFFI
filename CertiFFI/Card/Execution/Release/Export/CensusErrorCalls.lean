/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.OtherChecked
public import CertiFFI.Card.Execution.Release.Export.Breakpoint
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (atomicErrorCalls debugErrorCalls dsbErrorCalls gcsCalls memoryKinds memorySubsetCalls pacErrorCalls undefinedErrorCalls)
open IsaWitness.Release.Export.Proof.Faults (wideCallKinds wideErrorCalls)
open IsaWitness.Release.Export.Faults (ErrorCallQ nonDirect simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
open IsaWitness.Release.Export.Profile
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FaultOrderProfile

theorem tagErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.tagRead, .tagWrite, .atomicRCW, .writePO] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | tagRead _ _ | tagWrite _ _ _ | atomicRCW _ _ _ _ | writePO _ _ _ _ _ _ =>
      exact (hq.scope : False).elim
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc op => cases op <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem excludedErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.tagRead, .tagWrite, .atomicRCW, .gcsPush, .gcsPop, .debug] r
      @term := by
  intro α a u hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with e | e | e | e | e | e
  · exact tagErrorCalls _ _ _ a u (by simp [e])
  · exact tagErrorCalls _ _ _ a u (by simp [e])
  · exact tagErrorCalls _ _ _ a u (by simp [e])
  · exact gcsCalls _ a u (by simp [e])
  · exact gcsCalls _ a u (by simp [e])
  · exact debugErrorCalls _ a u (by simp [e])


variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem censusErrorCalls {ks : List CallKind} (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (sub : ∀ k ∈ ks, k ∈ d.witness.effects.calls)
    (out : ∀ k ∈ ks, k ∉ [CallKind.takeException, .sys, .userSys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap]) :
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness) ks x @PartTakenTerm := by
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have fp := (facts.census_enc_v2 inv s c acc H _ _ d.inInv).1
  have ctx := (formGapCtx H reach form).1
  intro α a u hk hi hq
  have declared := sub _ hk
  have skip := out _ hk
  by_cases memory : a.kind ∈ memoryKinds
  · exact memorySubsetCalls (ks := [a.kind]) H reach form (by simpa using declared)
      (by simpa using memory) a u (by simp) hi hq
  by_cases wide : a.kind ∈ wideCallKinds
  · exact wideErrorCalls (ks := [a.kind]) d H reach _ (by simpa using wide)
      (by simpa using declared) a u (by simp) hi (by
        have scope := hq.scope
        cases a with
        | mem op =>
          cases op <;> first | exact scope | simp [Call.kind, Mem.Call.kind, wideCallKinds] at wide
        | _ => exact scope)
  cases e : a.kind with
  | atomic => exact atomicErrorCalls ctx fp.2.2 _ a u (by simp [e]) hi hq
  | exclusivePass =>
    exact IsaWitness.Release.Export.Monitor.passErrorCalls _ fp.2.2.2.1 (facts.reachExec_execInv H reach).2.1
      (facts.memPremises_reachExec H reach H.memCfg) a u (by simp [e]) hi hq
  | pac =>
    have rc := rc_mem_callWrites (e ▸ declared : CallKind.pac ∈ d.witness.effects.calls)
    exact pacErrorCalls ctx fp.2.2.2.1 (List.mem_insert_of_mem (List.mem_append_right _ rc))
      _ a u (by simp [e]) hi hq
  | failDsbTransaction => exact dsbErrorCalls _ a u (by simp [e]) hi hq
  | writePO => exact tagErrorCalls _ _ _ a u (by simp [e]) hi hq
  | tagRead | tagWrite | atomicRCW | gcsPush | gcsPop | debug =>
    exact excludedErrorCalls _ _ _ a u (by simp [e]) hi hq
  | undefinedFault | softwareBreakpoint =>
    exact undefinedErrorCalls _ _ _ a u (by simp [e]) hi hq
  | defect δ =>
    cases a with
    | mem op => cases op <;> contradiction
    | sys op => cases op <;> contradiction
    | userSys op => cases op <;> contradiction
    | exc op => cases op <;> contradiction
    | defect op => exact (hq.scope : False).elim
    | _ => contradiction
  | _ => simp [e, memoryKinds, simpleKinds, wideCallKinds] at skip memory wide

theorem censusErrorCalls_nonDirect (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (out : ∀ k ∈ d.witness.effects.calls, k ∉ [CallKind.sys, .userSys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap]) :
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness) (nonDirect d.witness.effects.calls)
      x @PartTakenTerm := by
  refine censusErrorCalls H reach form (fun _ h => (List.mem_filter.mp h).1) ?_
  intro k h hit
  obtain ⟨mem, ne⟩ := List.mem_filter.mp h
  rcases List.mem_cons.mp hit with rfl | bad
  · simp at ne
  exact out k mem bad

end CertiFFI.Card.Execution.Release.Export.Faults
