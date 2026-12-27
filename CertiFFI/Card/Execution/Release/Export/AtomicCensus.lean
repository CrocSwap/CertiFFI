/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Release.Export.CensusCycle
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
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
open CertiFFI.Card.Execution.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
open CertiFFI.Card.Execution.Release.Export.Profile

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open CertiFFI.Card.Execution.Release.Export.FaultOrderProfile
open IsaWitness.Release.Instruction.Syndrome
open IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Step.S3CallSub

theorem atomicProjection {W : Footprint} (hw : WriteFpOK W)
    (a64 : x.regs.PSTATE.nRW = 0#1) (back : DataMemoryBacked x) (hi : ExecInvP W x r)
    {k : Nat} {va : BitVec 64} {cmp op : BitVec k} {ad : AccessDescriptor}
    (args : MemAtomicPremise r va cmp op ad) :
    RunOK2 (ExecInvP W x) (fun t => projRegs t = projRegs x) (TakenRegs x)
      (MemAtomic va cmp op ad r) := by
  have normal := IsaWitness.Cycle.Export.S3CallSub.callSub.memAtomic hw a64 back hi.1 args
  obtain ⟨n, rfl, cfg, scope, atc, mem, so, le, sz, chunks, _⟩ := args
  have data : (ad.acctype == .AccessType_IFETCH) = false := by rw [atc.gpr]; rfl
  have result := Facts.memAtomic_step (Done := fun t => CycleEpilogueReady t ∧
      projRegs t = projRegs r) cmp op scope atc mem so le sz chunks
    (fun before hr _ _ => alignmentAbort_taken_with_terminal ad va scope.plain.2.2.2.1
      (abort_projection_terminal hi.1.1.1 data before hr))
    (fun before _ fault _ hr _ _ shape access =>
      abort_projection_terminal hi.1.1.1 (by rw [access]; exact data) before hr
        va fault before shape rfl rfl)
  rcases result with ⟨old, final, ok, regs, _⟩ | ⟨final, trap, ep, eq⟩
  · rw [ok] at normal ⊢
    exact ⟨normal, by rw [regs]; exact hi.2⟩
  exact Syndrome.runOK2P_of_taken trap fun _ => ⟨ep, eq.trans (projRegs_of_execInvP hi)⟩

theorem atomicErrorCalls {W : Footprint} (ctx : GapCtx fullInventory W x)
    (hw : WriteFpOK W) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.atomic] x @term := by
  intro α a u hk hi hq
  cases a with
  | mem mop =>
    cases mop with
    | atomic va cmp op ad =>
      obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := ctx.reach
      have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
      obtain ⟨_, back, a64, _⟩ := facts.reachExec_execInv H reach
      have args := facts.memAtomicArgs_of_gapCtx va cmp op ad H reach H.noMteStoreOnly
        back hi.1 hq.scope
      have key := atomicProjection hw a64 back hi args
      refine ⟨fun _ => key, fun _ => ?_⟩
      change RunOK2 _ _ _ (MemAtomic va cmp op ad u)
      cases h : MemAtomic va cmp op ad u with
      | ok => trivial
      | error err t => rw [h] at key; cases err <;> exact key
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem atomicKinds : ∀ g ∈ formsAtomic,
    ((fullInventory g).map fun w => w.effects.calls.all ((.atomic :: memoryKinds).contains ·)) =
      some true := by decide +kernel

theorem atomicExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsAtomic) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have canon := H.invCanon _ _ d.inInv
  have ks := atomicKinds _ h
  rw [canon] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  have args := scope357 (real := real) start f x r dr w d cs reach form
  have checked := faultOrder_of_checkedProfile checkedAtomic _ h _ canon
  obtain ⟨quiet, arg⟩ := checked.2.2 cs form.1 real d.fields
  obtain ⟨ctx, init⟩ := formGapCtx H reach form
  refine exit_of_faultCase H directEntry reach form args (.inr ⟨init, arg _, quiet, ?_⟩)
  intro α a u hk
  have member := (List.mem_filter.mp hk).1
  rcases List.mem_cons.mp (ks _ member) with atom | mem
  · have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
    have fp := (facts.census_enc_v2 inv s c acc H _ _ d.inInv).1
    exact atomicErrorCalls ctx fp.2.2 _ a u (List.mem_singleton.mpr atom)
  exact memorySubsetCalls (ks := [a.kind]) H reach form (by simpa using member)
    (by simpa using mem) a u (by simp)

end CertiFFI.Card.Execution.Release.Export.Faults
