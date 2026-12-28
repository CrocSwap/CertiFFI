/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Progress
public import OSWitness.Machine.Boundary
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild

/-! Read a given EL0 to EL0 cycle of a ready state backwards: it fetched
its code word, selected a form and case, and the case program completed. -/
open IsaWitness.Release.Export.CardCycle (cycleExc_el_ne0)
open IsaWitness.Release.Export.CardNoRetry (noSee_of_nonRaiser nonRaiser_of_word not_noTargetRetry)
open IsaWitness.Release.Export.CardProgress (noNmi_of_intCfg quiet_cycleTakePending)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.Retry
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

/-- The instruction arm of a cycle that fetched `w`. -/
structure Ran {inv : InventoryWitnesses} (s t : State) (w : BitVec 32) (a e b : State)
    (d : DecodedForm inv) (cs : Case d.witness.spec.Fields) : Prop where
  reach : ∃ f drawn, ReachExec (seeReset s) f a drawn w
  form : ExecForm Rat inv w a e d cs
  run : (cs.prog Rat d.fields).run e = .ok () b ∨
    ((cs.prog Rat d.fields).run e = .error (.User (.Error_ExceptionTaken ())) b ∧
      b.regs.PSTATE.EL = 0#2)
  done : EndOfInstructionPost b t

theorem Ready.invertedWith {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (exclude : (∀ sF sX drawn v, ReachExec (seeReset s) sF sX drawn v → v = w) →
      ¬ NoTargetRetryV2 Rat fullInventory (seeReset s) t)
    (cycle : SailCycleV42 Rat s t) (el : t.regs.PSTATE.EL = 0#2) :
    ∃ a e b, ∃ (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
      Ran s t w a e b d cs := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  have hIn : InScope (seeReset s) (seeReset s).regs._PC acc c := by
    cases H.tr <;> assumption
  have al : (seeReset s).regs._PC.toNat % 4 = 0 := by
    change s.regs._PC.toNat % 4 = 0
    rw [r.atPC]; exact r.aligned
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, al,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  obtain ⟨b0, b1, b2, b3, eq, code⟩ := r.code
  have fw : fetchWord? (seeReset s) (seeReset s).regs._PC = some w := by
    change fetchWord? (seeReset s) s.regs._PC = some w
    rw [r.atPC, ← eq]
    exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code
  have fetchOk := fun s4 drawn (hr : ReachFetch (seeReset s) s4 drawn) =>
    IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hr fw sc
  have hw0 : ∀ sF sX drawn v, ReachExec (seeReset s) sF sX drawn v → v = w := by
    rintro sF sX drawn v ⟨s4, hRF, hF, -⟩
    obtain ⟨sF', h⟩ := fetchOk s4 drawn hRF
    rw [h] at hF
    cases hF
    rfl
  have ready := H.ready
  have user : Debug.UserCtx (seeReset s) :=
    ⟨ready.el0, ready.aarch64, ready.noAArch32Above, ready.securityEncoding, ready.aa64el0,
      ready.census.pmuCounters⟩
  obtain ⟨req, s1, hd, htpi, -⟩ :=
    quiet_cycleTakePending user (noNmi_of_intCfg H.intCfg) r.quiet
  obtain ⟨t', hrun, hout, -, -⟩ :=
    s3_body_of_notTaken_proved Rat fullInventory (seeReset s) c acc H B.hcs B.hWR B.hRS hd htpi
  have same : t' = t := by
    have top : (__TopLevel (real := Rat) () : SailM Unit) (seeReset s) = .ok () t := cycle
    rw [top] at hrun
    cases hrun
    rfl
  subst same
  rcases hout with out | retry
  · cases out with
    | exc cls h => exact absurd el (cycleExc_el_ne0 h)
    | instr v sFetch a e b d cs hform hfetch hexec hmid hend _ =>
      obtain ⟨sF, drawn, hre⟩ := hexec
      have := hw0 sF a drawn v hre
      subst this
      exact ⟨a, e, b, d, cs, ⟨sF, drawn, hre⟩, hform, hmid, hend⟩
  · exact absurd retry (exclude hw0)

theorem Ready.inverted {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cycle : SailCycleV42 Rat s t) (el : t.regs.PSTATE.EL = 0#2) :
    ∃ a e b, ∃ (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
      Ran s t w a e b d cs := by
  apply CertiFFI.Card.Walk.Ready.invertedWith r _ cycle el
  intro hw0
  exact not_noTargetRetry (fun _ _ h => h) (fun sF sX drawn v f reach hf =>
    nonRaiser_of_word nr f (hw0 sF sX drawn v reach ▸ hf))

/-- The decoder view of the same cycle. A word outside the SEE raisers is
decoded directly, so the selected case program is the decoder itself at the
reached state. The second arm of the result is the early end of an
instruction that returns to EL0 through a taken exception. -/
structure Decoded {inv : InventoryWitnesses} (s t : State) (w : BitVec 32) (a b : State)
    (d : DecodedForm inv) : Prop where
  reach : ∃ f drawn, ReachExec (seeReset s) f a drawn w
  form : classify inv w = some d
  ready : UserReady d.form a
  running : Halted () a = .ok false a
  exec : CycleExecReady a
  result : (__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a = .ok () b ∨
    ((__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a =
        .error (.User (.Error_ExceptionTaken ())) b ∧ b.regs.PSTATE.EL = 0#2)
  done : EndOfInstructionPost b t

/-- From the instruction arm alone, under the S3 hypotheses of the start,
for any inventory inside the full one. -/
theorem Ran.decoded {inv : InventoryWitnesses} {s t : State} {w : BitVec 32} {a e b : State}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : Ran s t w a e b d cs) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (H : S3HypFullG fullInventory inv (seeReset s) c acc)
    (sub : ∀ f W, inv f = some W → fullInventory f = some W) :
    Decoded s t w a b d := by
  obtain ⟨⟨sF, drawn, hre⟩, ⟨hcs, hctx, arm⟩, run, done⟩ := h
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  rcases arm with ⟨hd, rfl⟩ | ⟨d0, c0, ex, hd0, hc0, _, herr, see, _⟩
  · obtain ⟨hUR, hnoHalt, hCER, _⟩ :=
      facts.s3_partReadyExec inv (seeReset s) c acc H sF e drawn w d hre hd
    have agree := IsaWitness.Std.Cycle.Proof.s7_classify_decode_agrees inv w d hd cs hcs
      Rat e.regs._PC.toNat e hUR hctx
    exact ⟨⟨sF, drawn, hre⟩, hd, hUR, hnoHalt, hCER, by rw [agree]; exact run, done⟩
  · have no := noSee_of_nonRaiser (real := Rat)
      (nonRaiser_of_word nr d0.form (IsaWitness.Cycle.Proof.User.classify_form hd0))
      d0.witness c0 d0.fields a e ex (sub _ _ d0.inInv) hc0 herr
    rw [no] at see
    cases see

theorem Ready.decoded {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cycle : SailCycleV42 Rat s t) (el : t.regs.PSTATE.EL = 0#2) :
    ∃ a b, ∃ d : DecodedForm fullInventory, Decoded s t w a b d := by
  obtain ⟨a, e, b, d, cs, h⟩ := CertiFFI.Card.Walk.Ready.inverted r nr cycle el
  obtain ⟨c, acc, f, B⟩ := r.start
  exact ⟨a, b, d, h.decoded nr B.H fun _ _ h => h⟩

/-- What the end of a completed reference instruction keeps: every location
outside the end frame, and a branch type that is not the reset one. -/
theorem Ran.ended {inv : InventoryWitnesses} {s t : State} {w : BitVec 32} {a e b f : State}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : Ran s t w a e b d cs) (B : IsaWitness.Release.Export.S3Rebuild.Start Rat inv s c acc w f)
    (cycle : SailCycleV42 Rat s t)
    (ok : (cs.prog Rat d.fields).run e = .ok () b) :
    (∀ l : Loc, (∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] b.regs t.regs) ∧
      BttNotReset b.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.s3V2Leaves_of_remaining
  obtain ⟨sF, drawn, hre⟩ := h.reach
  have kept := IsaWitness.Release.Export.SvebM1b.kit_hend_of (w := w) B.H B.hcs B.hWR B.hRS cycle a e b d cs h.form ⟨sF, drawn, hre⟩ ok
  refine ⟨kept, ?_⟩
  obtain ⟨hW, sP, hP, hU⟩ := IsaWitness.Std.Cycle.InstrFrame.instrOk_phases B.H B.hcs B.hWR B.hRS cycle hre h.form ok
  obtain ⟨⟨hSR, hNS⟩, -⟩ := hW
  obtain ⟨u, t', ev, done, btt, -⟩ := IsaWitness.Std.SveV1.finishRetired ⟨hSR, hNS⟩
  cases ev.symm.trans hP
  cases done.symm.trans hU
  have same := kept (.field .Branchtypetaken) (by decide +kernel)
  have eq := congrArg (·.Branchtypetaken) (same _ (List.mem_singleton_self _))
  simp only [Loc.copy] at eq
  unfold BttNotReset at btt ⊢
  rw [eq]; exact btt

/-- The decoder at the reached state is the selected case program. -/
theorem Ran.same {inv : InventoryWitnesses} {s t : State} {w : BitVec 32} {a e b : State}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : Ran s t w a e b d cs) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (H : S3HypFullG fullInventory inv (seeReset s) c acc)
    (sub : ∀ f W, inv f = some W → fullInventory f = some W) :
    (__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a =
      (cs.prog Rat d.fields).run e := by
  obtain ⟨⟨sF, drawn, hre⟩, ⟨hcs, hctx, arm⟩, run, done⟩ := h
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  rcases arm with ⟨hd, rfl⟩ | ⟨d0, c0, ex, hd0, hc0, _, herr, see, _⟩
  · obtain ⟨hUR, hnoHalt, hCER, _⟩ :=
      facts.s3_partReadyExec inv (seeReset s) c acc H sF e drawn w d hre hd
    exact IsaWitness.Std.Cycle.Proof.s7_classify_decode_agrees inv w d hd cs hcs
      Rat e.regs._PC.toNat e hUR hctx
  · have no := noSee_of_nonRaiser (real := Rat)
      (nonRaiser_of_word nr d0.form (IsaWitness.Cycle.Proof.User.classify_form hd0))
      d0.witness c0 d0.fields a e ex (sub _ _ d0.inInv) hc0 herr
    rw [no] at see
    cases see

/-- The reference decode of a ready state together with what its end keeps
when the decode completed. -/
theorem Ready.ended {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cycle : SailCycleV42 Rat s t) (el : t.regs.PSTATE.EL = 0#2) :
    ∃ a b, ∃ d : DecodedForm fullInventory, Decoded s t w a b d ∧
      ((__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a = .ok () b →
        (∀ l : Loc, (∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, y.overlaps l = false) →
          Agree [l] b.regs t.regs) ∧ BttNotReset b.regs) := by
  obtain ⟨a, e, b, d, cs, h⟩ := CertiFFI.Card.Walk.Ready.inverted r nr cycle el
  obtain ⟨c, acc, f, B⟩ := r.start
  refine ⟨a, b, d, h.decoded nr B.H fun _ _ h => h, fun ok => ?_⟩
  rw [h.same nr B.H fun _ _ h => h] at ok
  exact h.ended B cycle ok

/-- A successful decoder at every reached input excludes both retry arms even
when some other encoding in the same form can raise SEE. -/
theorem Ready.endedOfSuccess {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (ok : ∀ f a drawn, ReachExec (seeReset s) f a drawn w →
      ∃ b, (__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a = .ok () b)
    (cycle : SailCycleV42 Rat s t) (el : t.regs.PSTATE.EL = 0#2) :
    ∃ a b, ∃ d : DecodedForm fullInventory, Decoded s t w a b d ∧
      ((__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a = .ok () b →
        (∀ l : Loc, (∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, y.overlaps l = false) →
          Agree [l] b.regs t.regs) ∧ BttNotReset b.regs) := by
  obtain ⟨c,acc,f,B⟩ := r.start
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have success {a g drawn} {d : DecodedForm fullInventory} {cs : Case d.witness.spec.Fields}
      (reach : ReachExec (seeReset s) g a drawn w) (cl : classify fullInventory w = some d)
      (mem : cs ∈ d.witness.spec.cases) (ctx : cs.ctx.Holds a.regs) :
      ∃ b, (cs.prog Rat d.fields).run a = .ok () b := by
    obtain ⟨ur,_⟩ := facts.s3_partReadyExec fullInventory _ c acc B.H g a drawn w d reach cl
    obtain ⟨b,done⟩ := ok g a drawn reach
    rw [IsaWitness.Std.Cycle.Proof.s7_classify_decode_agrees fullInventory w d cl cs mem
      Rat a.regs._PC.toNat a ur ctx] at done
    exact ⟨b,done⟩
  obtain ⟨a,e,b,d,cs,h⟩ := CertiFFI.Card.Walk.Ready.invertedWith r (t := t) (by
    rintro hw ⟨g,a,drawn,v,d,cs,_,_,_,_,reach,cl,mem,ctx,err,_⟩
    have eq := hw g a drawn v reach
    subst v
    obtain ⟨_,done⟩ := success reach cl mem ctx
    rw [done] at err
    cases err) cycle el
  obtain ⟨g,drawn,reach⟩ := h.reach
  obtain ⟨mem,ctx,arm⟩ := h.form
  rcases arm with ⟨cl,eq⟩ | ⟨d0,cs0,_,cl,mem,ctx,err,_⟩
  · subst e
    obtain ⟨ur,running,exec,_⟩ := facts.s3_partReadyExec fullInventory _ c acc B.H g a drawn w d reach cl
    have same := IsaWitness.Std.Cycle.Proof.s7_classify_decode_agrees fullInventory w d cl cs mem
      Rat a.regs._PC.toNat a ur ctx
    obtain ⟨_,done⟩ := success reach cl mem ctx
    rcases h.run with run | ⟨err,_⟩
    · exact ⟨a,b,d,⟨h.reach,cl,ur,running,exec,.inl (same.trans run),h.done⟩,
        fun _ => h.ended B cycle run⟩
    · rw [done] at err
      cases err
  · obtain ⟨_,done⟩ := success reach cl mem ctx
    rw [done] at err
    cases err

end CertiFFI.Card.Walk
end
