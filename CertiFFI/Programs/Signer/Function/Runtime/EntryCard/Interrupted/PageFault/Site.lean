/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserEntryFlags
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpMissing
public import CertiFFI.Card.Interrupt.Paired
public import CertiFFI.Card.Interrupt.Ram

/-! The read of an `ldp` whose first byte has no readable translation: both words are never read,
the first half takes a data abort at the address of the load. -/

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open)
open IsaWitness.Release.Export.SvebM1b (ldpProg pairLoad_cases)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp reach_regs run_setRegs run_test site_view)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
open Sail ArmFull ArmFull.Functions
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std (State)
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Forms.Impl.Forms.AddSubShift (rd64)
open IsaWitness.Release.Export.TwoRunCallNodes
open IsaWitness.Release.Export.SveV1Closed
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

/-- The `ldp` form's index. -/
abbrev see : Int := IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex

/-- The address an `ldp` reads. -/
abbrev target (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (r : Regs) : BitVec 64 :=
  rd64 x.Rn r + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x

/-- The access of an `ldp`, for the descriptor `D` the model draws. -/
abbrev access (D : AccessDescriptor) (r : Regs) : AccessDescriptor :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D r

/-- The `ldp`'s one memory call. -/
abbrev call (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (D : AccessDescriptor) (r q : Regs) :=
  Call.mem (IsaWitness.Std.Mem.Call.readP (target x r) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (access D q) true)

/-- No alternative of the translation succeeds at an address without a readable byte. -/
theorem no_ok {s : State} {va : BitVec 64} {c : Cfg} (backed : DataMemoryBacked s)
    (cfg : cfgAt s va = some c) (miss : el0ReadByte? s va = none) {alt : Alt}
    (h : alt ∈ (translate c (memOf s) ⟨false, true, false, true⟩ va).alts)
    {pa : Nat} {a : Attrs} {g p : Bool} (hok : alt.outcome = .ok pa a g p) : False := by
  have ok : okResult (translate c (memOf s) ⟨false, true, false, true⟩ va) =
      some (pa, alt.update) := by
    rcases IsaWitness.Std.Translate.Proof.dataTranslation_cases
      c (memOf s) ⟨false, true, false, true⟩ va rfl with ⟨alt0, pa0, a0, g0, p0, alts, ok0⟩ | faults
    · rw [alts, List.mem_singleton] at h
      subst h
      unfold okResult
      rw [alts]
      cases alt with
      | mk outcome update => simp only at hok; subst hok; rfl
    · obtain ⟨k, l, hf⟩ := faults alt h
      rw [hf] at hok
      cases hok
  have pb := backed.pageBacked va c cfg _ rfl alt h pa a g p hok
  have bk := pb.2 (pa % 4096) (Nat.mod_lt _ (by decide))
  have eq : pageBase pa + pa % 4096 = pa := by unfold pageBase; omega
  rw [eq] at bk
  unfold el0ReadByte? at miss
  rw [cfg] at miss
  simp only [bind, Option.bind, ok, bk.2, need, Bool.not_false, ite_true] at miss
  have there := bk.1
  cases hu : alt.update with
  | none =>
    rw [hu] at miss
    change s.mem.get? pa = none at miss
    rw [miss] at there
    cases there
  | some u =>
    rw [hu] at miss
    have := (IsaWitness.Release.TwoRun.PairReadScopeAF.isSome_applyUpdate_iff c.ee s.mem u pa).mpr
      (.inl there)
    rw [miss] at this
    cases this

/-- An error of the `ldp`'s program is the error of its memory call. -/
theorem call_error {real : Type} [SailReal real] (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
    (hRn : x.Rn.toNat ≠ 31) (p : Prog)
    (hp : ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix see [] (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x))) (s : State)
    (hbti : btiFault { s with regs := Register.SEE.set see s.regs } = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    {e : Sail.Error ArmFull.exception} {t : State} (herr : p.run s = .error e t) :
    ∃ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set see s.regs ∧
      st.mem = s.mem ∧ (call x D s.regs (Register.SEE.set see s.regs)).run st = .error e t := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := Register.SEE.set see s.regs }
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix see [] (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x))).run s =
      (ldpProg x).run s' := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run s' = _
      rw [run_test, hbti]
      rfl
  have htc : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.tc x = true := by
    simp [IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.tc, hRn]
  rw [hrun] at herr
  unfold ldpProg at herr
  rw [htc] at herr
  obtain ⟨st, D, est, mst, hok, herr'⟩ := pairLoad_cases x.Rn x.Rt x.Rt2
    (IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x) hRn s' hlse
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
  refine ⟨st, D, est, mst, ?_⟩
  rcases hc : (call x D s'.regs s'.regs).run st with ⟨v, t2⟩ | ⟨e2, t2⟩
  · obtain ⟨t', ht, -⟩ := hok v t2 hc
    rw [ht] at herr
    cases herr
  · rw [herr' e2 t2 hc] at herr
    cases herr
    exact hc

/-- At the read of an `ldp` whose first byte is unreadable, the call takes a data abort at the
address of the load, before any other effect. -/
theorem site_abort {canon inv : InventoryWitnesses} {s sF s0 st : State} {c : Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (half : (target x s.regs).toNat % 16 = 8)
    (miss : el0ReadByte? s (target x s.regs) = none) {D : AccessDescriptor}
    (est : st.regs = Register.SEE.set see s0.regs) (mst : st.mem = s0.mem)
    {e : Sail.Error ArmFull.exception} {t : State}
    (err : (call x D s0.regs (Register.SEE.set see s0.regs)).run st = .error e t) :
    e = .User (.Error_ExceptionTaken ()) ∧
      ∃ d, AbortedAt st d (access D st.regs) true (target x s.regs) t := by
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  obtain ⟨phase, back, mem, ei⟩ :=
    IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) reach H.memCfg
  have phaseU := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready (s := s0) see phase
  have phaseS : CycleExecReady st :=
    ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.stepReady_same_regs est
      phaseU.1, by rw [est]; exact phaseU.2⟩
  obtain ⟨bS, mS, eS⟩ := IsaWitness.Std.SveV1.sveWalkFrame back mem ei est mst phaseS
  obtain ⟨rd, -, -⟩ := site_view hCL hS4 H reach sep est mst
  have hva : target x s0.regs = target x s.regs := by
    unfold target rd64
    rw [(reach_regs hS4 H reach).1]
  rw [← est] at err
  unfold call at err
  rw [hva] at err
  generalize target x s.regs = va at half miss err ⊢
  have hNonSec : NonSecureCycle st.regs := eS.1.1.1.2
  have hTme : featureAt st.regs .FEAT_TME = false := eS.1.1.2.1.1.2.1
  have hss : IsaWitness.Forms.Impl.Mem.security0 st.regs = SecurityState.SS_NonSecure := by
    have h1 := hNonSec.1
    have h2 := hNonSec.2.1
    have h3 := hNonSec.2.2
    change IsaWitness.Std.Mem.security0 st.regs = SecurityState.SS_NonSecure
    unfold IsaWitness.Std.Mem.security0
    rw [h1, h2, h3]
    rfl
  have htme : IsaWitness.Forms.Impl.Mem.tmeFlag st.regs = false := by simp [IsaWitness.Forms.Impl.Mem.tmeFlag, hTme]
  have S := IsaWitness.Release.Export.ReadReadyView.accScope_accGPR0 D st.regs hss htme
  obtain ⟨d, sc⟩ := S3V2Surge.inScope_of_execInvW' bS eS va _ S.el0 S.nonsecure S.kind S.plain
  have view : accessOf (access D st.regs) true = ⟨false, true, false, true⟩ :=
    IsaWitness.Release.Export.GprLoadAccess.accessOf_load true D st.regs
  have none : el0ReadByte? st va = none := (rd va).trans miss
  have bad : ∀ alt ∈ (translate d (memOf st) (accessOf (access D st.regs) true) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → False := by
    rw [view]
    exact fun alt h pa a g p ok => no_ok bS sc.cfg none h ok
  have cross : Cross st va 16 (access D st.regs) d :=
    { scope := sc
      gpr := rfl
      memory := mS
      width := .inr rfl
      aligned := by unfold isAligned; simp; omega
      crosses := fun h => by
        have := inQuantity16_toNat h (by decide) (by decide)
        omega
      little := bS.littleEndian _
      ready := phaseS
      frame := eS.1.1.2.1 }
  change (IsaWitness.Std.Mem.Call.readP va 16 (access D st.regs) true).run st = .error e t at err
  rcases readX_node cross (accGPR0_load false true D st.regs)
      (fun alt h pa a g p ok => (bad alt h pa a g p ok).elim)
      (fun low u post => by
        obtain ⟨alt, h, pa, a, g, p, ok, -⟩ := post
        exact (bad alt h pa a g p ok).elim) with
    ⟨fin, mid, low, high, ok, -⟩ | ⟨tE, taken, now | ⟨low, mid, post, -⟩⟩
  · rw [ok] at err
    cases err
  · rw [taken] at err
    cases err
    exact ⟨rfl, d, sc, rfl, phaseS, eS.1.1.2.1, now.1, now.2⟩
  · obtain ⟨alt, h, pa, a, g, p, ok, -⟩ := post
    exact (bad alt h pa a g p ok).elim

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
end
