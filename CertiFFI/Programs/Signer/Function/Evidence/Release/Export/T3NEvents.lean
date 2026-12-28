/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.Pmu
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.DcTranslate
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NPage
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NBegin
public import CertiFFI.Card.FetchOnly.Recorded
public import CertiFFI.Card.Rules.Release.Export.FetchFrame68
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserFetchBound
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserCycleEvents
open IsaWitness.Release.Export.Nop (nop_case)
open IsaWitness.Release.Export.SvebM1b (btiCases_shape case_transfer regProg site_bti)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Assumptions (RunPremises)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.Nop
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Forms.Impl

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

open IsaWitness.Release CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.InstrFrame
open Sail ArmFull ArmFull.Functions
open CertiFFI.Card.Rules.Release.Export.S3RebuildMem IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3RebuildFromFrame IsaWitness.Release.Export.CodeFetchView
set_option maxRecDepth 20000
open IsaWitness.Std.Leak IsaWitness.Std.Leak.FetchND.V3 IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Arch.S3Fetch IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.Cycle.L3A
open IsaWitness.Std.MemModel.Bridge

private theorem fetchLog {real : Type} [SailReal real] {s f sf x : State}
    {w : BitVec 32} {c : Cfg} {acc : AccessDescriptor} {draw : __InstrEnc × BitVec 32}
    (B : Start real fullInventory s c acc w f)
    (page : Page s) (desc : descOk s.regs._PC = true) (nu : NoUpdate (seeReset s) c acc)
    (r : ReachExec (seeReset s) sf x draw w) : WordLog (seeReset s) x := by
  haveI := IsaWitness.Export.S3Fetch.facts
  let fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts := inferInstance
  let ec : IsaWitness.ModelIface.Step.S3ExecChain.Facts := inferInstance
  let tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts := inferInstance
  have H := B.H
  have out := (IsaWitness.Export.S4.s4_fetchInstr _ _ _ H.ready H.syncCfg H.hacc H.tr
    H.hnoIllegal H.noResidual).1
  have run : RunPremises (seeReset s) c acc :=
    ⟨H.ready.el0,H.ready.aarch64,H.ready.seeClean,H.ready.noTx,H.hacc,H.tr,H.noResidual,
      H.hnoReset,H.hnoIllegal⟩
  obtain ⟨sc,cfg,word,_⟩ := IsaWitness.Release.Export.Fetch68.mapped H.ready run H.noStep
    out B.hfetch
  obtain ⟨m,rf,fetch,mid⟩ := r
  have entry := (reachFetchHyp H).exec
  have same := prefixFrame entry.1 rf
  have pcEq : m.regs._PC = (seeReset s).regs._PC := by rw [same.1]; rfl
  obtain ⟨ready,me,_,regs⟩ := ec.reachFetch_step entry rf
  have sc' := fa.fetchScopeF_of_same same (fa.fetchScopeF_ss _ true
    (fa.fetchScopeF_it _ false (fa.fetchScopeF_pipe (seeReset s)
      ⟨sc.ready.el0,sc.ready.aarch64,sc.ready.legal,sc.ready.aligned,
        sc.softwareStepOff,sc.scope⟩)))
  have scope : FetchScope m :=
    ⟨⟨sc'.1,sc'.2.1,sc'.2.2.1,sc'.2.2.2.1,by rw [regs]; exact H.noStep⟩,
      sc'.2.2.2.2.1,sc'.2.2.2.2.2⟩
  let v := _update_EDSCR_Type_PipeAdv (Exception.edscrB (seeReset s).regs) 1#1
  have cm : cfgAt m m.regs._PC = some c := by
    rw [pcEq,fa.cfgAt_pref _ m v _ same.1]; exact cfg
  have wm : fetchWord? m m.regs._PC = some w := by
    rw [pcEq,fa.fetchWord_pref _ m v _ same.1 me]; exact word
  have cl : cfgAt launch s.regs._PC = some c := (page.reset.cfg _).symm.trans cfg
  have host : runVal (TranslationRegime EL0) m = some .Regime_EL20 := by
    obtain ⟨_,l⟩ := tf.cfgAt_facts cl
    obtain ⟨_,a⟩ := tf.cfgAt_facts cm
    rw [a.regime,← l.regime]; exact regime
  have mm : memOf m = memOf (seeReset s) := by unfold memOf; rw [me]
  have b : ∀ a ∈ (translate c (memOf m) fetchAccess m.regs._PC).reads, a + 8 ≤ 2^64 := by
    have ml : memOf m = byte := by
      rw [mm,← mem]; unfold memOf; rw [page.reset.same]
    unfold descOk at desc
    rw [cl] at desc
    simp only [Option.any_some,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at desc
    rw [ml,pcEq]
    exact fun a ha => Nat.le_trans (desc.2 a ha) (by decide)
  unfold NoUpdate at nu
  rw [fa.ifetchAcc_access H.hacc] at nu
  have hit : __FetchInstr m.regs._PC m = .ok (.__A64,w) sf := by rw [pcEq]; exact fetch
  have log : WordLog m sf := fetchReadLog scope cm wm host ready.1.off.mdscr.2
    (hde_of_off ready.1.off) b (by rw [pcEq,mm]; exact nu) hit
  have pre : m.events = (seeReset s).events := same.2.2.2
  have post : x.events = sf.events := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.L3A.MidNoDataV3.mid_events _ _ _ _ _ mid
  obtain ⟨es,e,h⟩ := log
  exact ⟨es,by rw [post,e,pre],h⟩

open IsaWitness.Std.BtiStep (bumps)
private theorem bumpLog (ks : List Nat) (p : Prog) (x y : State)
    (h : (bumps ks p).run x = .ok () y) :
    ∃ z, p.run z = .ok () y ∧ z.regs = x.regs ∧ z.events = x.events := by
  induction ks generalizing x with
  | nil => exact ⟨x,h,rfl,rfl⟩
  | cons k ks ih =>
    exact ih {x with choiceOcc := x.choiceOcc.insert k (x.choiceOcc.getD k 0 + 1)} h

private theorem btiLog {k : Int} {ks : List Nat} {p q : Prog} {x y : State}
    (shape : BtiShape k ks q p)
    (off : ∀ z : State, z.regs = Register.SEE.set k x.regs → btiFault z = false)
    (silent : ∀ z, q.run z = .ok () y → y.events = z.events)
    (run : p.run x = .ok () y) : y.events = x.events := by
  obtain ⟨bt,rfl⟩ := shape
  obtain ⟨z,rz,regs,ev⟩ := bumpLog ks
    (if bt then .test btiFault
      (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => q) q else q)
    {x with regs := Register.SEE.set k x.regs} y run
  refine (silent z ?_).trans ev
  cases bt
  · exact rz
  · simp only [ite_true] at rz
    conv at rz => lhs; unfold Prog.run
    simp only [bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,off z regs,
      Bool.false_eq_true,ite_false] at rz
    exact rz

private theorem bodyLog {real : Type} [SailReal real] [SailReal.Laws real]
    {s sf x y : State} {c : Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    {draw : __InstrEnc × BitVec 32} (i : Initial w)
    (H : S3HypFullG fullInventory fullInventory s c acc)
    (bt : s.regs.PSTATE.BTYPE = 0#2) (r : ReachExec s sf x draw w)
    {d : DecodedForm fullInventory} (cl : classify fullInventory w = some d)
    {cs : Case d.witness.spec.Fields} (cm : cs ∈ d.witness.spec.cases)
    (run : (cs.prog real d.fields).run x = .ok () y) : y.events = x.events := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  have off (k : Int) (z : State) (hz : z.regs = Register.SEE.set k x.regs) :
      btiFault z = false := by
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr k H r bt
    unfold btiFault at h ⊢
    rw [hz]; exact h
  have move (rd : BitVec 5) (cf : classifyForm w = some Forms.MoveWide.Movz.form)
      (enc : Forms.MoveWide.Movz.data.encode (zeroMove rd) = w) : y.events = x.events := by
    have sh := case_transfer (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := quiet))
      rfl H.invCanon _ Forms.MoveWide.Movz.data rfl w cf (zeroMove rd) enc _
      (btiCases_shape _ _ _ (zeroMove rd) _ _ _ (zeroProg rd) real) d cl cs cm
    apply btiLog (q := regProg [4658] (setZero rd) (Forms.MoveWide.footprint (zeroMove rd)))
      sh (off _) _ run
    intro z h
    have e := congrArg (fun a : State => a.events) (EStateM.Result.ok.inj h).2.symm
    exact e
  cases i with
  | fp => exact move _ entryMoves.1.1 entryMoves.1.2
  | lr => exact move _ entryMoves.2.1 entryMoves.2.2
  | nop =>
    apply btiLog (nop_case (real := real) d cl cs cm) (off _) _ run
    intro z h
    exact congrArg (fun a : State => a.events) (EStateM.Result.ok.inj h).2.symm

private theorem cycleLog {real : Type} [SailReal real] [SailReal.Laws real] {s t : State}
    (step : Step real s t) : WordLog s t := by
  obtain ⟨c,acc,f,w,B,i,nu⟩ := step.start
  obtain ⟨run,out,noex,_⟩ := step.run
  cases out with
  | exc k e => exact (noex k e).elim
  | instr v sf x x' y d cs frm fetch rr _ _ _ =>
    rw [B.hfetch] at fetch
    cases fetch
    obtain ⟨f',draw,r⟩ := rr
    obtain ⟨cm,ctx,route⟩ := frm
    have normal := i.runs (real := real) B.H step.pre.bt r
    rcases route with ⟨cls,rfl⟩ | ⟨d',cs',_,cl,cm',_,fail,-⟩
    · obtain ⟨z,ok,_⟩ := normal d cls cs cm
      have head := fetchLog B step.pre.page step.desc nu r
      have middle := bodyLog i B.H step.pre.bt r cls cm ok
      obtain ⟨ready,p,hp,endRun⟩ := instrOk_phases B.H B.hcs B.hWR B.hRS run r
        ⟨cm,ctx,.inl ⟨cls,rfl⟩⟩ ok
      have sr := ready.1.1
      obtain ⟨u,hu,_,_,ev,_⟩ :=
        IsaWitness.Std.Debug.Off.pmu_quiet z sr.off sr.user PMU_EVENT_INST_RETIRED
      obtain ⟨v,hv,ready',_⟩ :=
        CycleExecuteFrames.pmu_ready_config z sr PMU_EVENT_INST_RETIRED
      rw [hp] at hu hv
      cases hu
      cases hv
      have tail := userEnd_events ready'.off.speIdle endRun
      have last : t.events = x'.events := tail.trans (ev.trans middle)
      obtain ⟨es,eq,h⟩ := head
      exact ⟨es,by rw [last,eq]; rfl,h⟩
    · obtain ⟨_,ok,_⟩ := normal d' cl cs' cm'
      rw [ok] at fail
      cases fail

/-- The log suffix consists solely of bounded fetch and translation reads and markers. -/
theorem Step.events {real : Type} [SailReal real] [SailReal.Laws real] {s t : State}
    (step : Step real s t) :
    ∀ e ∈ t.events.toList.drop s.events.size, Thread.InRange e ∧ IsaWitness.Std.MemModel.Bridge.FetchOnly e := by
  obtain ⟨es,eq,h,_⟩ := cycleLog step
  rw [eq,← Array.length_toList,List.drop_left]
  intro e he
  have a := h e he
  cases e with
  | memRead pa n v k tag =>
    obtain ⟨b,rfl|rfl⟩ := a
    · exact ⟨b,rfl⟩
    · exact ⟨b,rfl⟩
  | memWrite _ _ _ _ _ _ => exact False.elim a
  | _ => exact ⟨True.intro,True.intro⟩


/-- Every such cycle actually logged a four-byte instruction read. -/
theorem Step.payload {real : Type} [SailReal real] [SailReal.Laws real] {s t : State}
    (step : Step real s t) : ∃ pa va, ConcurrencyInterfaceV1.Event.memRead pa 4 (some va)
      (.AK_ifetch ()) false ∈ t.events.toList.drop s.events.size := by
  obtain ⟨es,eq,_,h⟩ := cycleLog step
  rw [eq,← Array.length_toList,List.drop_left]
  exact h

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
