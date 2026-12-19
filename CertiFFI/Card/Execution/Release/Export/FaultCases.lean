/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.FaultCase
public import CertiFFI.Card.Execution.Cycle.Export.FaultRun

/-! # User L2 (M9) Register projection for exact and fault-ordered error cases. -/

@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

def ErrorCallQ {α : Type} (u : State) (a : Call α) : Prop :=
  LandScopeQ357S u a ∧ CensusEncQV2 u a

def DirectQ {α : Type} (u : State) (a : Call α) : Prop :=
  ErrorCallQ u a ∧ FaultArg u a

/-- Primitive entry fact needed only for direct exception calls. The return address and
offset are fixed by the fault-order check, including on a retry. -/
def DirectEntryProjection : Prop :=
  ∀ (u : State) (el : BitVec 2) (rec : ExceptionRecord), CycleExecReady u →
    ExecFrame u.regs →
    PartTakenQ u (.exc (.takeException el rec u.regs._PC 0)) →
    ∃ t, (Call.exc (.takeException el rec u.regs._PC 0)).run u =
      .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs u

theorem directErrorCall (entry : DirectEntryProjection) (W : Footprint) (r : State) :
    ErrorCalls @DirectQ W [.takeException] r @PartTakenTerm := by
  intro α a u hk hi ha
  have d : a.kind = .takeException := List.mem_singleton.mp hk
  cases a with
  | mem op => cases op <;> contradiction
  | sys op => cases op <;> contradiction
  | userSys op => cases op <;> contradiction
  | exc e =>
    cases e with
    | takeException el rec ret off =>
      obtain ⟨hq, arg⟩ := ha
      obtain ⟨rfl, rfl⟩ := arg
      have hw := hi.1.1.1
      obtain ⟨t, taken, ep, proj⟩ := entry u el rec hw.1 hw.2.1 (hq.2.1 trivial)
      rw [taken]
      constructor <;> intro _ <;>
        exact ⟨by simp [AllowedExc, IsExceptionTaken],
          fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hi)⟩⟩
    | _ => contradiction
  | _ => contradiction

/-- Only the direct primitive uses the extra return-PC and offset facts. -/
theorem errorCalls_direct {W : Footprint} {ks : List CallKind} {r : State}
    (direct : ErrorCalls @DirectQ W [.takeException] r @PartTakenTerm)
    (others : ErrorCalls @ErrorCallQ W (nonDirect ks) r @PartTakenTerm) :
    ErrorCalls @DirectQ W ks r @PartTakenTerm := by
  intro α a u hk hi ha
  by_cases h : a.kind = .takeException
  · exact direct a u (by simp [h]) hi ha
  exact others a u (List.mem_filter.mpr ⟨hk, by simpa using h⟩) hi ha.1

variable {inv : InventoryWitnesses}

def ErrorCase (real : Type) [SailReal real] (r : State) (d : DecodedForm inv)
    (cs : Case d.witness.spec.Fields) : Prop :=
  Prog.Returns (cs.prog real d.fields) ∨
  ∃ term : ∀ {α : Type}, Call α → Prop,
    Prog.ErrorQuiet (Exception.Iesb.entryReadLocs ++ errorOrderUserLocs) @term
      (cs.prog real d.fields) ∧
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness) d.witness.effects.calls r @term

def FaultCase (real : Type) [SailReal real] (x r : State) (d : DecodedForm inv)
    (cs : Case d.witness.spec.Fields) : Prop :=
  ExecInvP (censusWritesFp d.witness) x r ∧
  (cs.prog real d.fields).CallArgs @FaultArg (fun _ => True) ∧
  Prog.ErrorQuiet (Exception.Iesb.entryReadLocs ++ errorOrderUserLocs) @PartTakenTerm
    (cs.prog real d.fields) ∧
  ErrorCalls @ErrorCallQ (censusWritesFp d.witness) (nonDirect d.witness.effects.calls) x
    @PartTakenTerm

def OtherFormRegs (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State) : Prop :=
  ∀ sF sX drawn w sExec (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
    ∀ u, (∀ e, (cs.prog real d.fields).run sExec = .error (.User e) u →
        (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW sX u → projRegs u = projRegs sExec) ∧
      ((cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) u →
        u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs sExec)

variable {real : Type} [SailReal real] [SailReal.Laws real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    [IsaWitness.ModelIface.ModelFacts.ForArch] [RestoreAlg.Facts] [RestoreCompose.Facts]

theorem CheckedFaults.faultCase {fs : List Form} (checked : CheckedFaults fs)
    {f x r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (H : S3HypFullG fullInventory inv s c acc) (reach : ReachExec s f x drawn w)
    (form : ExecForm real inv w x r d cs) (mem : d.form ∈ fs)
    (simple : ErrorCalls @ErrorCallQ (censusWritesFp d.witness) simpleKinds x @PartTakenTerm) :
    FaultCase real x r d cs := by
  obtain ⟨init, fa, hq, sub⟩ := checked.at_case H reach form mem
  exact ⟨init, fa, hq, fun a u hk => simple a u (sub _ hk)⟩

omit hF [RestoreCompose.Facts] in
private theorem restart {W : Footprint} {x r : State} (h : ExecInvP W x r) :
    ExecInvP W r r := by
  obtain ⟨ready, frame, kmc, it, _, _⟩ := h.1.1.1
  have ti : TakenInv r r :=
    ⟨rfl, fun _ hn => (hn rfl).elim,
      fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ ht => ht⟩
  exact execInvP_start ⟨⟨⟨ready, frame, kmc, it, fun _ => rfl, ti⟩,
    fun k _ => LocAlg.copy_self k _⟩, RestoreAlg.Facts.restore_self _ _⟩

theorem exit_of_faultCase [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [RestoreComposeMono.Facts] [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    (H : S3HypFullG fullInventory inv s c acc)
    (entry : DirectEntryProjection)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (facts : ErrorCase real r d cs ∨ FaultCase real sX r d cs) :
    ∀ u, (∀ e, (cs.prog real d.fields).run r = .error (.User e) u →
        (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW sX u → projRegs u = projRegs r) ∧
      ((cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u →
        u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs r) := by
  intro u
  have cen := hF.census_enc_v2 inv s c acc H _ _ d.inInv
  have safe := hF.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have frames := hF.framesOk_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have sets := cen.1.1 real cs form.1 d.fields
  have allowed := cen.2.2.1 real cs form.1 d.fields
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  let W := censusWritesFp d.witness
  have hd : W.Pairwise Exception.Disj := cen.1.2.2.2.1
  have calls := d.witness.effects.calls_ok cs form.1 real d.fields
  have result : RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((cs.prog real d.fields).run r) := by
    rcases facts with
      (ret | ⟨term, hq, ok⟩) | ⟨init, fa, hq, others⟩
    · obtain ⟨v, eq⟩ := ret r
      rw [eq]
      trivial
    · exact faultRun hd (restart (formGapCtx H reach form).2)
        hq sets calls allowed safe frames scope ok
    · have res := faultRun hd init hq sets calls allowed safe frames
        (Prog.CallArgs.and scope fa) (errorCalls_direct (directErrorCall entry W sX) others)
      have eq : TakenRegs r = TakenRegs sX := by
        funext t
        simp only [TakenRegs, projRegs_of_execInvP init]
      rw [eq, projRegs_of_execInvP init]
      exact res
  constructor
  · intro e he hk _
    have no : IsExceptionTaken e = false := by
      cases e <;> simp [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken] at hk ⊢
    rw [he] at result
    simpa only [no, Bool.false_eq_true, ite_false] using result.2
  · intro he
    rw [he] at result
    simpa only [TakenRegs, IsExceptionTaken, ite_true] using result.2

theorem otherFormRegs_of_faultCases [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [RestoreComposeMono.Facts] [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    (H : S3HypFullG fullInventory inv s c acc)
    (entry : DirectEntryProjection)
    (facts : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs →
      ErrorCase real r d cs ∨ FaultCase real sX r d cs) : OtherFormRegs real inv s := by
  intro sF sX drawn w r d cs reach form args
  exact exit_of_faultCase H entry reach form args (facts sF sX drawn w r d cs reach form)

end CertiFFI.Card.Execution.Release.Export.Faults
