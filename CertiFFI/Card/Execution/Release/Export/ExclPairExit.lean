/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Release.Export.BranchCensus
public import CertiFFI.Card.Execution.Release.Export.ExclPairOrder
public import CertiFFI.Card.Execution.Release.Export.BranchOrder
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
open IsaWitness.Forms LoadStore.Exclusive
def CheckedPair (fs : List Form) : Prop :=
  ∀ g ∈ fs, ∀ w : FormWitness g, fullInventory g = some w →
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, PairOrder (cs.prog real x)

private theorem pairCons {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d)
    (hOrd : ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x, PairOrder (cs.prog real x))
    (rest : CheckedPair fs) : CheckedPair (f :: fs) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | tail
  · unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
    split at hw
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans eq)
      cases hw
      exact hOrd
    contradiction
  exact rest g tail w hw

open PairOrder

theorem checkedPair : CheckedPair formsExclPair := by
  refine pairCons LDXP.data rfl ?_ <| pairCons LDAXP.data rfl ?_ <| fun _ h => nomatch h
  · refine BranchOrder.eodCases LDXP.prog LDXP.form.seeIndex [] ?_
    exact fun b _ => PairOrder.decode b _ _ _ _ _
  · refine BranchOrder.eodCases LDAXP.prog LDAXP.form.seeIndex [] ?_
    exact fun b _ => PairOrder.decode b _ _ _ _ _

theorem exclPairKinds : ∀ g ∈ formsExclPair,
    ((fullInventory g).map fun w => w.effects.calls.all
      ((CallKind.defect .ldxpOverlap128 :: memoryKinds).contains ·)) = some true := by
  decide +kernel

theorem pairCalls (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsExclPair) : ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      d.witness.effects.calls x @PartTakenTerm := by
  have ks := exclPairKinds _ h
  rw [H.invCanon _ _ d.inInv] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  intro α a u hk
  rcases List.mem_cons.mp (ks _ hk) with defect | mem
  · intro hi hq
    cases a with
    | mem op => cases op <;> contradiction
    | sys op => cases op <;> contradiction
    | userSys op => cases op <;> contradiction
    | exc op => cases op <;> contradiction
    | defect op => exact (hq.scope : False).elim
    | _ => contradiction
  exact memorySubsetCalls (ks := [a.kind]) H reach form (by simpa using hk)
    (by simpa using mem) a u (by simp)

theorem exclPairExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsExclPair) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have args := scope357 (real := real) start f x r dr w d cs reach form
  have order := checkedPair _ h _ (H.invCanon _ _ d.inInv) cs form.1 real d.fields
  have init := (formGapCtx H reach form).2
  intro u
  have cen := hF.census_enc_v2 inv s c acc H _ _ d.inInv
  have frames := hF.framesOk_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have sets := cen.1.1 real cs form.1 d.fields
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  let W := censusWritesFp d.witness
  have hd : W.Pairwise Exception.Disj := cen.1.2.2.2.1
  have calls := d.witness.effects.calls_ok cs form.1 real d.fields
  have result := order ⟨(hF.reachExec_execInv H reach).2.1,
    hF.memPremises_reachExec H reach H.memCfg⟩ hd (pairCalls H reach form h) calls
    sets frames _ scope r init trivial
  have eq : TakenRegs r = TakenRegs x := by
    funext t
    simp only [TakenRegs, projRegs_of_execInvP init]
  rw [← eq, ← projRegs_of_execInvP init] at result
  constructor
  · intro e he hk _
    have no : IsExceptionTaken e = false := by
      cases e <;> simp [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken] at hk ⊢
    rw [he] at result
    simpa only [no, Bool.false_eq_true, ite_false] using result.2
  · intro he
    rw [he] at result
    simpa only [TakenRegs, IsExceptionTaken, ite_true] using result.2

end CertiFFI.Card.Execution.Release.Export.Faults
