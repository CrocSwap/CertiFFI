/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserEntryFlags
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageFault.Site
public import CertiFFI.Card.Interrupt.Entry.MakeInput
public import CertiFFI.Card.Interrupt.Abort
public import CertiFFI.Card.Interrupt.AbortClass
public import CertiFFI.Card.Interrupt.SameView
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.QuietPoll
public import OSWitness.Contract.SpaceDefs
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComparatorStep

/-! An `ldp` whose first byte has no readable translation is one whole cycle into the kernel: a
data abort that reports the address of the load, with the user state and memory unchanged. -/

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0)
open IsaWitness.Release.Export.SvebM1b (case_transfer ldpProg ldp_shape site_bti)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp site_mem)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
open Sail ArmFull ArmFull.Functions
open OSWitness.Machine OSWitness.Contract
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Std (State)
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Std.Exception (TranslationFaultShape)
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.FaultProjection
open IsaWitness.Release.Export.SveV1Closed CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
  arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Fetch_FetchWord
  step_S3ExecSet step_S3ExecChain step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
  arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
  arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
  arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_AFDB
  arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
  arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl s3V2Top_Facts s3V2Top_Leaves
  arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
  arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
  arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame modelFacts_Model_LocFrame_Restore step_S3Undef
  arch_S3ProfileOff arch_S3Interrupt step_S3SyncEnd step_StepFacts
  arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1
  arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved
  arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0
  arch_Fetch_Receipt_Lo32_Open

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

/-- Neither the fetch at the PC nor the read at `va` asks for a table update. -/
structure Calm (s : State) (va : BitVec 64) : Prop where
  fetch : ∀ c, cfgAt s s.regs._PC = some c →
    ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts, alt.update = none
  read : ∀ c, cfgAt s va = some c →
    ∀ alt ∈ (translate c (memOf s) ⟨false, true, false, true⟩ va).alts, alt.update = none

/-- What the kernel sees of a load that faults at `va`: everything else is as before. -/
structure Faulted (s t : State) (va : BitVec 64) : Prop where
  kind : (entryOf s t).kind = .sync
  ec : (entryOf s t).ec = 0x24#6
  far : (entryOf s t).far = va
  back : (entryOf s t).returnPC = s.regs._PC
  level : t.regs.PSTATE.EL = 1#2 ∨ t.regs.PSTATE.EL = 2#2
  cfg : ∀ v, cfgAt t v = cfgAt s v
  mem : t.mem = s.mem
  user : userSide t = userSide s

/-- What the taken abort leaves, from the read to the end of the cycle. -/
theorem finish {s sF sX st tE t : State} {c d : Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {D : AccessDescriptor} {va : BitVec 64}
    (F : SveV1.FetchHyp s c acc) (hst : seeReset s = s) (reach : ReachExec s sF sX drawn w)
    (host : ∀ x c', cfgAt s x = some c' → c'.regime = .Regime_EL20)
    (save : SaveProfile s) (tables : Tables s) (calm : Calm s va)
    (chip : MatchesChipFull gb10 s.regs)
    (est : st.regs = Register.SEE.set see sX.regs) (mst : st.mem = sX.mem)
    (abort : AbortedAt st d (access D st.regs) true va tE) (hend : SyncEnd tE t) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
      t.regs.bank_BitVec_64 (Exception.farOf t.regs.PSTATE.EL) = va ∧
      (∀ v, cfgAt t v = cfgAt s v) ∧ t.mem = s.mem ∧ userSide t = userSide s := by
  have rs : resetSeeV42 s = s := hst
  have el : s.regs.PSTATE.EL = 0#2 := F.ready.el0
  have frame := IsaWitness.Release.Export.TwoRunReachExec.reachFrame F reach
  have here : cfgAt s s.regs._PC = some c := by
    cases F.tr with
    | mapped h _ _ => exact h.cfg
    | fault _ _ h _ _ => exact h.cfg
  have memX : sX.mem = s.mem := by
    obtain ⟨pa, u, tr, up⟩ := IsaWitness.Std.SveV1.reachUpdate F reach
    obtain ⟨a, g, p, alts⟩ := _root_.IsaWitness.Std.UserView.okResult_singleton _ _ _ tr
    have zero : u = none := calm.fetch _ here _ (by rw [alts]; exact List.mem_singleton_self _)
    subst zero
    exact up
  have memS : st.mem = s.mem := mst.trans memX
  have inp : InputFrame s sX := inputOfFetch (by rw [rs]; exact frame) (by rw [rs]; exact here) el
    tables
  have cfgS : ∀ v, cfgAt st v = cfgAt sX v := fun v =>
    (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
      { sX with regs := Register.SEE.set see sX.regs } st v est).trans
      (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt sX see v)
  have walk : WalkFrame s st := inp.walks.retarget cfgS mst
  have cfgD : cfgAt s va = some d := (walk.cfg va).symm.trans abort.1.cfg
  have frameX := frame
  rw [← rs] at frameX
  have featX : SaveFeatures sX := saveOfReach (s := s) (by rw [rs]; exact save.features) frameX
  have saveX : SaveProfile sX :=
    ⟨featX.el,featX.dit,featX.ssbs,featX.bti,by rw [frame.pstate]; exact save.zero⟩
  have saveS : SaveProfile st := by
    constructor <;> rw [est]
    · exact saveX.el
    · exact saveX.dit
    · exact saveX.ssbs
    · exact saveX.bti
    · exact saveX.zero
  obtain ⟨-, -, it⟩ := IsaWitness.Release.Export.TwoRunReplayReady.start F reach
  obtain ⟨u, done, proj, after, -⟩ := finishDataAbort abort (.inl rfl) (walk.tables tables)
    (host _ _ cfgD) saveS.features (by rw [est]; exact it) abort.2.2.2.1.2
  have same : u = t := by rw [hend.1] at done; cases done; rfl
  subst same
  have memE : tE.mem = st.mem := by
    obtain ⟨_, alt, _, chosen, _, _, _, _, _, _, _, _, _, _, _, out, _⟩ := abort.2.2.2.2.2.1
    have zero : alt.update = none := by
      have mo : memOf st = memOf s := by unfold memOf; rw [memS]
      rw [mo, show accessOf (access D st.regs) true = ⟨false, true, false, true⟩ from
        IsaWitness.Release.Export.GprLoadAccess.accessOf_load true D st.regs] at chosen
      exact calm.read _ cfgD _ chosen
    rw [zero] at out
    exact out
  have mem : u.mem = s.mem := hend.2.1.memPreserved.trans (memE.trans memS)
  have maps : ∀ v, cfgAt u v = cfgAt s v := (walk.trans after).cfg
  have regs : OSWitness.Machine.userRegs s = OSWitness.Machine.userRegs u := by
    have e : OSWitness.Machine.userRegs sX = OSWitness.Machine.userRegs st := by
      unfold OSWitness.Machine.userRegs projRegs
      rw [est]
      rfl
    exact (inp.regs.trans e).trans
      ((regsOfSaved saveS.el proj).exact ((btype_of_el saveS.el).trans saveS.zero))
  have chipS : MatchesChipFull gb10 st.regs := by
    rw [est]
    exact (IsaWitness.Std.SveV1.reachedMatch F chip reach).1
  obtain ⟨esr, far⟩ := abort.reported chipS hend
  exact ⟨esr, far, maps, mem, same_view maps mem regs.symm⟩

/-- **The faulting load.** From a cycle start with no interrupt pending, an `ldp` whose first byte
has no readable translation takes one whole cycle into the kernel. -/
theorem load_faults {real : Type} [SailReal real] [SailReal.Laws real] {s sF : State} {c : Cfg}
    {acc : AccessDescriptor} {w : BitVec 32}
    (B : Start real fullInventory s c acc w sF)
    (hst : seeReset s = s) (hal : s.regs._PC.toNat % 4 = 0)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (host : ∀ x c', cfgAt s x = some c' → c'.regime = .Regime_EL20)
    (bt : s.regs.PSTATE.BTYPE = 0#2) (fetch : fetchWord? s s.regs._PC = some w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cls : classifyForm w = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form)
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (enc : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false) (rn : x.Rn.toNat ≠ 31)
    (lo : (target x s.regs).toNat + 16 ≤ 2 ^ 55) (half : (target x s.regs).toNat % 16 = 8)
    (quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (save : SaveProfile s) (tables : Tables s) (calm : Calm s (target x s.regs))
    (chip : MatchesChipFull gb10 s.regs) (miss : el0ReadByte? s (target x s.regs) = none) :
    ∃ t, EntryStep real s t ∧ Faulted s t (target x s.regs) := by
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  obtain ⟨t, run, away⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpMissing.exitOfMissing B hst hal sep
      host bt fetch nr cls x enc sf ov rn lo (by
        have z : target x s.regs + BitVec.ofNat 64 0 = target x s.regs := by simp
        change (el0ReadByte? s (target x s.regs + BitVec.ofNat 64 0)).isSome = false
        rw [z, miss]; rfl)
  have H := B.H
  have hcs := B.hcs
  have hWR := B.hWR
  have hRS := B.hRS
  rw [hst] at H hcs hWR hRS
  have H' : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0) fullInventory s c acc := by
    rw [canon_eq_full]; exact H
  have F : SveV1.FetchHyp s c acc := reachFetchHyp H'
  -- no interrupt is taken
  have nmi : featureAt s.regs .FEAT_NMI = false := by
    obtain ⟨i, m, _⟩ := id chip
    exact m.2.2 .FEAT_NMI false (by
      change (core i).implemented _ = _
      unfold core
      split <;> rfl)
  have draw := IsaWitness.ModelIface.Step.TwoRun.cycleDraws_run s
  obtain ⟨s1, poll, -⟩ := IsaWitness.ModelIface.Arch.Export.QuietPoll.takePending_quiet s
    (IsaWitness.ModelIface.Step.TwoRun.cycleReq s.choiceState) F.exec.1.user nmi quiet
  obtain ⟨t', run', -, hcase, -, -⟩ :=
    s3_body_of_notTaken_proved real fullInventory s c acc H' hcs hWR hRS draw poll
  have same : t' = t := by rw [run] at run'; cases run'; rfl
  subst same
  -- level, vector and return address
  obtain ⟨el, levels, tEL, elr, vec⟩ : ∃ el : BitVec 2, (el = 1#2 ∨ el = 2#2) ∧
      t'.regs.PSTATE.EL = el ∧ t'.regs.bank_BitVec_64 (Exception.elrOf el) = s.regs._PC ∧
      t'.regs._PC.extractLsb' 7 2 = 0#2 := by
    rcases CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes.ldp_ne0_exit_poll I0 hI0
        hCL hS4 H' hcs hWR hRS sep host bt hal fetch cls x enc sf ov rn
        IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor lo run away with
      ⟨no, -⟩ | ⟨el, -, levels, -, tEL, -, elr, vec, -⟩
    · exact (no ⟨_, _, _, draw, poll⟩).elim
    · exact ⟨el, levels, tEL, elr, vec⟩
  -- the fetched word
  have fetchW : ∀ s4 drawn, ReachFetch s s4 drawn → ∃ sF,
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF := by
    intro s4 drawn hRF
    obtain ⟨sc4, pc4, fw4⟩ :=
      IsaWitness.Release.Export.FetchFaultAt.reach_fetch_scope H' hRF hal
    obtain ⟨sF, hF⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped s4 sc4 w
      (by rw [pc4, fw4]; exact fetch)
    rw [pc4] at hF
    exact ⟨sF, hF⟩
  have wordEq : ∀ sF sX drawn w', ReachExec s sF sX drawn w' → w' = w := by
    rintro sF sX drawn w' ⟨s4, hRF, hF, -⟩
    obtain ⟨sF', hF'⟩ := fetchW s4 drawn hRF
    rw [hF'] at hF
    cases hF
    rfl
  have shape := fun (d' : DecodedForm fullInventory) (hd' : classify fullInventory w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I0 hI0 (real := real) H'.invCanon _ IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.data rfl w cls x enc
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x)))
      (ldp_shape x sf ov real) d' hd' c' hc'
  -- an error of the program is the error of its read
  have readErr : ∀ sF sX drawn, ReachExec s sF sX drawn w → ∀ (d' : DecodedForm fullInventory),
      classify fullInventory w = some d' → ∀ c' ∈ d'.witness.spec.cases, ∀ e tE,
      (c'.prog real d'.fields).run sX = .error e tE → ∃ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set see sX.regs ∧ st.mem = sX.mem ∧
        (call x D sX.regs (Register.SEE.set see sX.regs)).run st = .error e tE :=
    fun sF sX drawn hre d' hd' c' hc' e tE herr =>
      call_error (real := real) x rn _ (shape d' hd' c' hc') sX (site_bti hS4 _ H' hre (.inl bt))
        (site_mem see H' hre).2.2.2.2 herr
  have noSee : ∀ sF sX drawn, ReachExec s sF sX drawn w → ∀ (d' : DecodedForm fullInventory),
      classify fullInventory w = some d' → ∀ c' ∈ d'.witness.spec.cases, ∀ e s1,
      (c'.prog real d'.fields).run sX = .error (.User e) s1 → IsSEE e = false := by
    intro sF sX drawn hre d' hd' c' hc' e s1 herr
    obtain ⟨st, D, -, -, hc⟩ := readErr sF sX drawn hre d' hd' c' hc' _ _ herr
    exact IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee _ (by intro h; cases h) st s1
      e hc
  have done : ((Boundary.entryEsr t').toNat >>> 26) % 64 = 0x24 ∧
      t'.regs.bank_BitVec_64 (Exception.farOf t'.regs.PSTATE.EL) = target x s.regs ∧
      (∀ v, cfgAt t' v = cfgAt s v) ∧ t'.mem = s.mem ∧ userSide t' = userSide s := by
    rcases hcase with h | ⟨cl, hs⟩ | hr
    · exact absurd h away
    · cases hs with
      | fetch _ s4 tE drawn hreach hseg _ _ =>
        obtain ⟨sF, hF⟩ := fetchW s4 drawn hreach
        rw [hF] at hseg
        cases hseg
      | taken _ sF sX sExec tE drawn w' d cs hexec hform hrunP _ hend =>
        obtain rfl := wordEq _ _ _ _ hexec
        obtain ⟨hc, -, harm⟩ := hform
        rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0, e, hd0, hc0, -, herr, hsee, -⟩
        · obtain ⟨st, D, est, mst, err⟩ := readErr sF sExec drawn hexec d hd cs hc _ _ hrunP
          obtain ⟨-, d', abort⟩ := site_abort H' hexec sep x half miss est mst err
          exact finish F hst hexec host save tables calm chip est mst abort hend
        · have hno := noSee sF sX drawn hexec d0 hd0 c0 hc0 e sExec herr
          rw [hsee] at hno
          cases hno
      | undefined sF sX sExec tU drawn w' d cs e hexec hform hrunP hkind _ _ =>
        obtain rfl := wordEq _ _ _ _ hexec
        obtain ⟨hc, -, harm⟩ := hform
        rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0, e0, hd0, hc0, -, herr, hsee, -⟩
        · obtain ⟨st, D, est, mst, err⟩ := readErr sF sExec drawn hexec d hd cs hc _ _ hrunP
          obtain ⟨he, -⟩ := site_abort H' hexec sep x half miss est mst err
          cases he
          exact absurd hkind (by decide)
        · have hno := noSee sF sX drawn hexec d0 hd0 c0 hc0 e0 sExec herr
          rw [hsee] at hno
          cases hno
    · obtain ⟨sF, sX, drawn, w', d, cs, e, s1, e', tE, hre, hd, hc, -, herr, hsee, -⟩ := hr
      obtain rfl := wordEq _ _ _ _ hre
      have hno := noSee sF sX drawn hre d hd cs hc e s1 herr
      rw [hsee] at hno
      cases hno
  obtain ⟨esr, far, maps, mem, user⟩ := done
  refine ⟨t', ⟨?_, F.ready.el0, away⟩, ?_, ?_, ?_, ?_, tEL ▸ levels, maps, mem, user⟩
  · change IsaWitness.Std.Cycle.machineTop real (seeReset s) = .ok () t'
    rw [hst]
    exact run
  · simp [entryOf, entryKindOf, vec]
  · change (Boundary.entryEsr t').extractLsb' 26 6 = 0x24#6
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.extractLsb'_toNat] using esr
  · change (if t'.regs.PSTATE.EL = 1#2 then t'.regs.bank_BitVec_64 .FAR_EL1
      else if t'.regs.PSTATE.EL = 2#2 then t'.regs.bank_BitVec_64 .FAR_EL2
      else t'.regs.bank_BitVec_64 .FAR_EL3) = _
    rw [← far]
    rw [tEL]
    rcases levels with rfl | rfl <;> rfl
  · change elrAt t'.regs = _
    rw [← elr]
    unfold elrAt
    rw [tEL]
    rcases levels with rfl | rfl <;> rfl

/-- The comparator's first instruction, `ldp x8, x11, [x1, #8]`. -/
def first : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩

/-- **The comparator's first load faults.** Its second input's first word lies at `x1 + 8`; if that
byte has no readable translation, the first cycle ends in the kernel. -/
theorem comparator_faults {real : Type} [SailReal real] [SailReal.Laws real] {s sF : State} {c : Cfg}
    {acc : AccessDescriptor}
    (B : IsaWitness.Release.Export.S3Rebuild.Start real fullInventory s c acc (words 0) sF)
    (hst : seeReset s = s) (hal : s.regs._PC.toNat % 4 = 0)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (host : ∀ x c', cfgAt s x = some c' → c'.regime = .Regime_EL20)
    (bt : s.regs.PSTATE.BTYPE = 0#2) (fetch : fetchWord? s s.regs._PC = some (words 0))
    (lo : (s.regs.gpr[1] + 8#64).toNat + 16 ≤ 2 ^ 55) (half : (s.regs.gpr[1] + 8#64).toNat % 16 = 8)
    (quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (save : SaveProfile s) (tables : Tables s) (calm : Calm s (s.regs.gpr[1] + 8#64))
    (chip : MatchesChipFull gb10 s.regs) (miss : el0ReadByte? s (s.regs.gpr[1] + 8#64) = none) :
    ∃ t, EntryStep real s t ∧ Faulted s t (s.regs.gpr[1] + 8#64) := by
  have e : target first s.regs = s.regs.gpr[1] + 8#64 := by
    have o : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset first = 8#64 := by
      decide +kernel
    unfold target
    rw [o]
    rfl
  rw [← e] at lo half calm miss ⊢
  exact load_faults B hst hal sep host bt fetch (by decide +kernel) (by decide +kernel) first
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lo half quiet save
    tables calm chip miss

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
end
