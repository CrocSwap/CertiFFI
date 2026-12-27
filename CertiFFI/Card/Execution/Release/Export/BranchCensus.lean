/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Assumptions.Premises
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

open IsaWitness.Release.Export.Faults (ErrorCallQ FaultArg)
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
open IsaWitness.Std.Forms.Branch

theorem branchFaultArg {p : Prog} (h : ∀ G, p.CallArgs @FaultArg G) (G : Regs → Prop) :
    (IsaWitness.Forms.Impl.EodCases.bteCall p).CallArgs @FaultArg G :=
  ⟨fun _ _ => trivial, fun _ => h _⟩

theorem branchFaultArg_actual {g : Form} {wit : FormWitness g}
    (h : g ∈ formsBranch) (canon : fullInventory g = some wit) :
    ∀ cs ∈ wit.spec.cases, ∀ (real : Type) [SailReal real] v G,
      (cs.prog real v).CallArgs @FaultArg G ∧
      (IsaWitness.Forms.Impl.EodCases.bteCall (cs.prog real v)).CallArgs @FaultArg G := by
  have all : ∀ op ∈ formsBranch,
      ((fullInventory op).map fun w => w.effects.calls.contains .takeException) =
        some false := by decide +kernel
  have no := all _ h
  rw [canon] at no
  have ne : CallKind.takeException ∉ wit.effects.calls := by simpa using no
  intro cs hc real _ v G
  have ok := callArgs_faultArg_of_noTake ne (wit.effects.calls_ok cs hc real v)
  exact ⟨ok G, branchFaultArg ok G⟩

theorem gcsCalls {W : Footprint} (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.gcsPush, .gcsPop] x @term := by
  intro α a u hk hi hq
  have off : featureAt u.regs .FEAT_GCS = false := hi.1.1.1.2.1.1.1.2.2.2.2.2.2.2.1
  have disabled : gcsPushAt u.regs = false := by
    simp only [gcsPushAt, gcsSelected, off, Bool.false_and]
  cases a with
  | mem op =>
    cases op with
    | gcsPush v | gcsPop v _ =>
      have on : gcsPushAt u.regs = true := hq.scope
      exact absurd (disabled.symm.trans on) (by decide)
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem branchKinds : ∀ g ∈ formsBranch,
    ((fullInventory g).map fun w => w.effects.calls.all
      (([CallKind.gcsPush, .gcsPop] ++ (CallKind.pac :: memoryKinds)).contains ·)) =
      some true := by decide +kernel

theorem branchCalls (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsBranch) : ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      d.witness.effects.calls x @PartTakenTerm := by
  have ks := branchKinds _ h
  rw [H.invCanon _ _ d.inInv] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  intro α a u hk
  rcases List.mem_append.mp (ks _ hk) with gcs | rest
  · exact gcsCalls _ a u gcs
  rcases List.mem_cons.mp rest with pac | mem
  · have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
    have fp := (facts.census_enc_v2 inv s c acc H _ _ d.inInv).1
    have rc := rc_mem_callWrites (pac ▸ hk : CallKind.pac ∈ d.witness.effects.calls)
    exact pacErrorCalls (formGapCtx H reach form).1 fp.2.2.2.1
      (List.mem_insert_of_mem (List.mem_append_right _ rc)) _ a u (List.mem_singleton.mpr pac)
  exact memorySubsetCalls (ks := [a.kind]) H reach form (by simpa using hk)
    (by simpa using mem) a u (by simp)

theorem branchExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsBranch) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have args := scope357 (real := real) start f x r dr w d cs reach form
  have order := checkedBranch _ h _ (H.invCanon _ _ d.inInv) cs form.1 real d.fields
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
  have result := order trivial hd (branchCalls H reach form h) calls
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
