/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Release.Export.HintCensus
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
@[expose] public noncomputable section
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
open IsaWitness.Forms.Impl.Forms.System CertiFFI.Card.Execution.Release.Export.FaultOrderProfile
open ProfileOrder
open IsaWitness.Forms.System.Missing11

theorem dsbErrorCalls {W : Footprint} (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.failDsbTransaction] x @term := by
  intro α a u hk hi hq
  cases a with
  | failDsbTransaction =>
    have tx : callInTransaction u.regs = true := hq.2.1 trivial
    have off : featureAt u.regs .FEAT_TME = false := hi.1.1.1.2.1.1.2.1
    simp [callInTransaction, off] at tx
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

private theorem debugOff {u : State} (ready : StepReady u) :
    haltedAt u.regs = false ∧ callHde u.regs = false := by
  obtain ⟨value, read, hde, _, status⟩ := ready.off.noHalt.edscr
  obtain ⟨t, run, _⟩ := read u ⟨rfl, rfl, rfl, rfl⟩
  have model : EDSCR_read () u = .ok (Exception.edscrB u.regs) u := rfl
  have eq := (EStateM.Result.ok.inj (model.symm.trans run)).1
  subst value
  constructor
  · change (!(_get_EDSCR_Type_STATUS (Exception.edscrB u.regs) == 1#6 ||
      _get_EDSCR_Type_STATUS (Exception.edscrB u.regs) == 2#6)) = false
    rcases status with h | h <;> rw [h] <;> decide
  · change (_get_EDSCR_Type_HDE (Exception.edscrB u.regs) != 0#1) = false
    rw [hde]
    decide

theorem debugErrorCalls {W : Footprint} (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.debug] x @term := by
  intro α a u hk hi hq
  cases a with
  | debug op =>
    obtain ⟨running, disabled⟩ := debugOff ((cycleExecReady_iff u).mp hi.1.1.1.1).1
    cases op with
    | changeState _ =>
      have h : haltedAt u.regs = true := hq.2.1 trivial
      exact absurd (running.symm.trans h) (by decide)
    | haltInstruction =>
      have h : callHde u.regs = true := hq.2.1 trivial
      exact absurd (disabled.symm.trans h) (by decide)
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

private theorem dsb_body (al : DSBAlias) (domain : MBReqDomain) (nxs : Bool)
    (types : MBReqTypes) : ProfileOrder (DsbBody.prog al domain nxs types) := by
  cases al <;> cases nxs <;> dsimp only [DsbBody.prog, DsbBody.barrier] <;>
    repeat' first
      | exact done
      | exact call (fun _ h => h) fun _ => done
      | apply skip
      | apply test
      | split

private theorem change_body (el : BitVec 2) (b : Bool) : ProfileOrder (debugChangeBody el b) :=
  test (eod b (call (fun _ h => h) fun _ => done)) (eod b fail)

private theorem halt_body (b : Bool) : ProfileOrder (HaltControl.prog b) := by
  refine skip (test ?_ (eod b fail))
  have ok : ProfileOrder HaltControl.finish := call (fun _ h => h) fun _ => done
  cases b
  · exact ok
  · exact Syndrome.errorQuiet_markCompatible ok

def guardedForms := [Dsb.form, DsbNxs.form, Hlt.form, Dcps1.form, Dcps2.form, Dcps3.form]

theorem checkedGuarded : CheckedProfile fullInventory guardedForms := by
  refine
    profileCons Dsb.data rfl ?_ <|
    profileCons DsbNxs.data rfl ?_ <|
    profileCons Hlt.data rfl ?_ <|
    profileCons Dcps1.data rfl ?_ <|
    profileCons Dcps2.data rfl ?_ <|
    profileCons Dcps3.data rfl ?_ <|
    CheckedProfile.nil
  · exact ⟨by decide +kernel, by decide,
      ProfileOrder.cases Dsb.exec _ [4098, 4099, 4100] fun _ => dsb_body _ _ _ _⟩
  · exact ⟨by decide +kernel, by decide,
      eodCases DsbNxs.body _ [] fun b _ => test (bump (eod b (dsb_body _ _ _ _))) (eod b fail)⟩
  · exact ⟨by decide +kernel, by decide, eodCases Hlt.body _ [] fun b _ => halt_body b⟩
  · exact ⟨by decide +kernel, by decide,
      eodCases (fun b (_ : Dcps1.Fields) => debugChangeBody 1#2 b) _ [] fun b _ => change_body _ b⟩
  · exact ⟨by decide +kernel, by decide,
      eodCases (fun b (_ : Dcps2.Fields) => debugChangeBody 2#2 b) _ [] fun b _ => change_body _ b⟩
  · exact ⟨by decide +kernel, by decide,
      eodCases (fun b (_ : Dcps3.Fields) => debugChangeBody 3#2 b) _ [] fun b _ => change_body _ b⟩

def guardedKinds := CallKind.debug :: .failDsbTransaction :: simpleKinds

theorem guardedCalls {W : Footprint} :
    ErrorCalls @ErrorCallQ W guardedKinds x @PartTakenTerm := by
  intro α a u hk
  rcases List.mem_cons.mp hk with dbg | rest
  · exact debugErrorCalls _ a u (List.mem_singleton.mpr dbg)
  rcases List.mem_cons.mp rest with dsb | simple
  · exact dsbErrorCalls _ a u (List.mem_singleton.mpr dsb)
  exact CertiFFI.Card.Execution.Release.Export.Primitive.simpleCalls _ _ a u simple

theorem guardedExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ guardedForms) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have canon := H.invCanon _ _ d.inInv
  have kinds : ∀ g ∈ guardedForms,
      ((fullInventory g).map fun w => w.effects.calls.all (guardedKinds.contains ·)) =
        some true := by decide +kernel
  have ks := kinds _ h
  rw [canon] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  have args := scope357 (real := real) start f x r dr w d cs reach form
  have checked := faultOrder_of_checkedProfile checkedGuarded _ h _ canon
  obtain ⟨quiet, arg⟩ := checked.2.2 cs form.1 real d.fields
  exact exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, arg _, quiet,
      fun a u hk => guardedCalls a u (ks _ (List.mem_filter.mp hk).1)⟩)

open CertiFFI.Card.Execution.Release.Export.SysCensusRest

theorem pending_split : ∀ g ∈ systemPending,
    g ∈ guardedForms ∨ g = Brk.form ∨ g ∈ systemUserSys ∨ g ∈ systemSys ∨
    g ∈ systemSupervisor ∨ g ∈ systemTimedWait := by decide +kernel

end CertiFFI.Card.Execution.Release.Export.Faults
