/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Release.Export.PacCensus
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5CP4
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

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

private theorem hint_output (d p n : BitVec 5) (sp : Bool)
    (op : BitVec 64 → BitVec 64 → PacOp) :
    ProfileOrder (IntegerPac.RegisterPac.output d p n sp op) :=
  peek fun _ => peek fun _ => call (fun _ h => h) fun _ => write fun _ => ⟨_, rfl⟩

private theorem auth_hint (key b : Bool) (m : Option PacHint.Mode) :
    ProfileOrder (PacHint.body key b m) := by
  cases m with
  | none => exact fail
  | some m =>
    exact eod b (test (peek fun _ => peek fun _ => call (fun _ h => h)
      fun _ => write fun _ => ⟨_, rfl⟩) done)

private theorem add_hint (op : BitVec 64 → BitVec 64 → PacOp) (b : Bool)
    (m : Option PacHint.Mode) : ProfileOrder (PacAddHint.program op b m) := by
  cases m with
  | none => exact fail
  | some m =>
    have tail : ProfileOrder (IsaWitness.Forms.Impl.EodCases.eodW b
        (PacAddHint.executeProg op m)) := eod b (test (hint_output _ _ _ _ _) done)
    dsimp only [PacAddHint.program, Option.elim]
    split
    · exact bump (test (skip (peek fun _ => Syndrome.errorQuiet_markCompatible tail))
        (peek fun _ => Syndrome.errorQuiet_markCompatible tail))
    · exact tail

private theorem isb_spe : ProfileOrder (IsbBody.spe .done) :=
  test (call (fun _ h => h) fun _ => done) done

def hintTable := [Autia.form, Autib.form, PaciaHint.form, PacibHint.form, XpacHint.form,
  Isb.form, Udf.form]

theorem checkedHints : CheckedProfile fullInventory hintTable := by
  refine
    profileCons Autia.data rfl ?_ <|
    profileCons Autib.data rfl ?_ <|
    profileCons PaciaHint.data rfl ?_ <|
    profileCons PacibHint.data rfl ?_ <|
    profileCons XpacHint.data rfl ?_ <|
    profileCons Isb.data rfl ?_ <|
    profileCons Udf.data rfl ?_ <|
    CheckedProfile.nil
  · exact ⟨by decide +kernel, by decide,
      eodCases Autia.body _ [] fun _ _ => auth_hint _ _ _⟩
  · exact ⟨by decide +kernel, by decide,
      eodCases Autib.body _ [] fun _ _ => auth_hint _ _ _⟩
  · exact ⟨by decide +kernel, by decide,
      eodCases PaciaHint.program _ [] fun _ _ => add_hint _ _ _⟩
  · exact ⟨by decide +kernel, by decide,
      eodCases PacibHint.program _ [] fun _ _ => add_hint _ _ _⟩
  · exact ⟨by decide +kernel, by decide,
      ProfileOrder.cases XpacHint.exec _ [] fun _ => test (hint_output _ _ _ _ _) done⟩
  · exact ⟨by decide +kernel, by decide,
      ProfileOrder.cases Isb.exec _ [] fun _ => call (fun _ h => h) fun _ =>
        test (call (fun _ h => h) fun _ => isb_spe) isb_spe⟩
  · exact ⟨by decide +kernel, by decide, eodCases Udf.body _ [] fun b _ => eod b fail⟩

theorem hintKinds : ∀ f ∈ hintTable,
    ((fullInventory f).map fun w => w.effects.calls.all ((.pac :: memoryKinds).contains ·)) =
      some true := by decide +kernel

theorem hintExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ hintTable) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have canon := H.invCanon _ _ d.inInv
  have ks := hintKinds _ h
  rw [canon] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  have args := scope357 (real := real) start f x r dr w d cs reach form
  have checked := faultOrder_of_checkedProfile checkedHints _ h _ canon
  obtain ⟨quiet, arg⟩ := checked.2.2 cs form.1 real d.fields
  exact exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, arg _, quiet, pacCalls H reach form ks⟩)

open CertiFFI.Card.Execution.Release.Export.SysCensusRest

def systemPending := [Brk.form, .dcps1_aarch64_instrs_system_exceptions_debug_exception,
    .dcps2_aarch64_instrs_system_exceptions_debug_exception,
    .dcps3_aarch64_instrs_system_exceptions_debug_exception, Hlt.form, Dsb.form, DsbNxs.form] ++
  systemUserSys ++ systemSys ++ systemSupervisor ++ systemTimedWait

theorem systemSplit : ∀ g ∈ residualOther,
    g ∈ systemStatic ∨ g ∈ hintTable ∨ g ∈ systemPending := by decide +kernel

def reducedMemory :=
  formsStructureLane ++ CertiFFI.Card.Execution.Memory.Lanes.formsStructureStores ++ formsWide

theorem reducedSplit : ∀ g ∈ remainingMemory,
    g ∈ pacTable ∨ g = Sve.Cntd.form ∨ g ∈ reducedMemory := by decide +kernel

def pending := systemPending ++ formsStructureLoads ++ reducedMemory ++ formsAtomic ++
  formsExclusive.drop 6 ++ formsExclPair ++ formsBranch

theorem reducedCycle (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) :
    ((EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∨
      ∃ f x dr w r, ∃ (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
        ReachExec s f x dr w ∧ ExecForm real fullInventory w x r d cs ∧
        d.form ∈ pending ∧ ¬ CaseExit s w d.form (cs.prog real d.fields) x r) ∧
      EntryHostPC s t := by
  obtain ⟨result, host⟩ := fullCycle start cfg hc nz
  refine ⟨result.imp_right ?_, host⟩
  rintro ⟨a, b, draw, word, v, dec, branch, reach, form, _, _, rest, bad⟩
  refine ⟨a, b, draw, word, v, dec, branch, reach, form, ?_, bad⟩
  simp only [pending, List.mem_append]
  rcases rest with sys | str | mem | other
  · rcases systemSplit _ sys with st | hint | rem
    · exact (bad (exactToCase (systemStaticExit start reach form st))).elim
    · exact (bad (exactToCase (hintExit start reach form hint))).elim
    grind only
  · grind only
  · rcases reducedSplit _ mem with pac | cnt | rem
    · exact (bad (exactToCase (pacExit start reach form pac))).elim
    · exact (bad (exactToCase (checkedPrewrite start reach form
        (List.mem_append_right _ (List.mem_singleton.mpr cnt))))).elim
    grind only
  · grind only

end CertiFFI.Card.Execution.Release.Export.Faults
