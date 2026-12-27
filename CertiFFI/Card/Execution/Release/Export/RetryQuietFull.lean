/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Strip
public import IsaWitness.Release.Export.RetryJoin
public import IsaWitness.Release.Export.EntryQuietJoin
public import IsaWitness.Release.Export.DirectExitFacts
import CertiFFI.Card.Execution.Release.Export.RetryTargets5
import IsaWitness.ModelIface.Step.Export.UserPacEvents
import IsaWitness.ModelIface.Step.Export.UserPacCheck
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Step.Export.UserPacFail
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSys
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import CertiFFI.Card.Execution.Cycle.Export.FaultRun
import IsaWitness.Forms.Export.CensusFull
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

/-! # User Lane L2 (`#131` `RetryQuietJoin`): full-inventory retry path with empty V3 data trace -/

open IsaWitness.Release.Export.Retry (retryPath_noDataV3)
open IsaWitness.Release.Export.RetryCerts5 (retryTargets5)
open IsaWitness.Release.Export.Faults (availableEL2)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2 IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Std.Exception IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.ModelIface.Step.Leak.L3A
open IsaWitness.ModelIface.Step.S3Pac
open IsaWitness.ModelIface.Step.S3DcVa (sI_same)
open IsaWitness.ModelIface.Step.Export.UserPacEvents
open IsaWitness.ModelIface.Step.Export.UserFp
open IsaWitness.Std.Leak (dataVATraceV3 eventDelta)
open IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry IsaWitness.Release.Export.UserEntry IsaWitness.Release.Export.Entry
open IsaWitness.Release.Export.Faults
open CertiFFI.Card.Execution.Release.Export.RetryTargets5 CertiFFI.Card.Execution.Release.Export.RetryCerts5
open IsaWitness.Forms.Impl

namespace CertiFFI.Card.Execution.Release.Export.RetryQuietFull
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option Elab.async false

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

private abbrev retryKindsNoPac : List CallKind :=
  [.branchTargetException, .fpAccessTrap, .takeException]

private abbrev retryKinds : List CallKind :=
  [.branchTargetException, .fpAccessTrap, .takeException, .pac]

private def IsAddStripPac : ∀ {α : Type}, State → Call α → Prop
  | _, _, .pac (.strip _ _) => True
  | _, _, .pac (.add .ia _ _) => True
  | _, _, .pac (.add .ib _ _) => True
  | _, _, .pac _ => False
  | _, _, _ => True

private theorem skipState_events (ks : List Nat) (s : State) :
    (skipState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem skipState_mem (ks : List Nat) (s : State) :
    (skipState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem skipState_tags (ks : List Nat) (s : State) :
    (skipState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem skipSites_run_local (ks : List Nat) (s : State) :
    skipSites ks s = .ok () (skipState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    simp only [skipSites, Bind.bind, EStateM.bind, IsaWitness.Std.occLabel_run, ih, skipState]
    rfl

private theorem callsNil_events_eq :
    ∀ {p : Prog}, p.Calls [] → p.DrawsSafe → ∀ s, (resultState (p.run s)).events = s.events
  | .done, _, _, _ => rfl
  | .raise _, _, _, _ => rfl
  | .setRegs _ _ _, .setRegs hk, hd, _ => callsNil_events_eq hk hd _
  | .bump _ _, .bump hk, hd, _ => callsNil_events_eq hk hd _
  | .skip ks k, .skip hk, hd, s => by
    simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      skipSites_run_local]
    exact (callsNil_events_eq hk hd (skipState (ks s.regs) s)).trans
      (skipState_events (ks s.regs) s)
  | .peek _ _, .peek hk, hd, s => callsNil_events_eq (hk _) (hd _) s
  | .test c kt ke, .test hkt hke, ⟨hdt, hde⟩, s => by
    simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
    split
    · exact callsNil_events_eq hkt hdt s
    · exact callsNil_events_eq hke hde s
  | .choose site gen k, .choose hk, ⟨hdraw, hd⟩, s => by
    obtain ⟨v, hv⟩ := IsaWitness.Std.undef_pure gen hdraw (nextLabel site s) (bumpState site s)
    simp only [Prog.run, Bind.bind, EStateM.bind, IsaWitness.Std.occLabel_run, hv]
    exact callsNil_events_eq (hk v) (hd v) (bumpState site s)
  | .call _ _, .call h _, _, s => nomatch h s

private theorem execInvW_setRegs {W : Footprint} {r u : State} (hWd : W.Pairwise Exception.Disj)
    (g : State → Regs → Regs) (fp : Footprint) (hset : CensusSet W g fp)
    (hdis : ∀ k ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ fp, LocAlg.overlap k l = false)
    (hfr : ∀ s, fp.Frames (g s)) (hi : ExecInvW W r u) :
    ExecInvW W r { u with regs := g u u.regs } := by
  have leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
  have hrcm : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts :=
    inferInstance
  have hw : ExecW r { u with regs := g u u.regs } :=
    leaves.prog_runOK_execInvTS_sets (E := fun _ => True) (cs := []) (rks := [])
      (Q := fun _ _ => True) (Term := fun _ => False) r W hWd
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (.setRegs g fp .done) (.inl ⟨hdis, trivial⟩) (ProgSetsSatI.setRegs hset .done)
      (.setRegs .done) (.setRegs .done) trivial (.setRegs hfr .done) trivial u hi
  refine ⟨⟨hw, fun k hk => LocAlg.agreeAt_trans (hi.1.2 k hk)
    (LocAlg.agreeAt_symm (LocAlg.frames_unchanged (hfr u) (fun l hl => hdis k hk l hl) u.regs))⟩,
    hrcm.restore_trans hWd _ _ _ hi.2 (hrcm.restore_frame_mono hset.1 (hfr u u.regs))⟩

private theorem prog_events_eq {W : Footprint} {r : State} {ks : List CallKind}
    (hWd : W.Pairwise Exception.Disj)
    {Q : ∀ {α : Type}, State → Call α → Prop}
    (hCall : ∀ {α : Type} (a : Call α) (u : State),
      a.kind ∈ ks → ExecInvW W r u → Q u a →
      (∀ v t, a.run u = .ok v t → ¬ PartTakenTerm a ∧ ExecInvW W r t ∧ t.events = u.events) ∧
      (∀ e t, a.run u = .error e t → t.events = u.events)) :
    ∀ {p : Prog} {G : Regs → Prop},
      p.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm →
      ProgSetsSatI (CensusSet W) p → p.Calls ks → p.DrawsSafe → p.FramesOK →
      p.CallArgs Q G → ∀ u, ExecInvW W r u → G u.regs →
      (resultState (p.run u)).events = u.events
  | .done, _, _, _, _, _, _, _, _, _, _ => rfl
  | .raise _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .setRegs g fp k, G, hq, .setRegs hset hk, .setRegs hc, hd, .setRegs hfr hfk, ha, u, hi, hG => by
    rcases hq with ⟨hdis, hqk⟩ | hnil
    · have hi' := execInvW_setRegs hWd g fp hset hdis hfr hi
      exact prog_events_eq hWd hCall hqk hk hc hd hfk ha _ hi' ⟨u, hG, rfl⟩
    · exact callsNil_events_eq hnil.1 hd _
  | .bump site k, G, hq, .bump hk, .bump hc, hd, .bump hfk, ha, u, hi, hG =>
    prog_events_eq (p := k) hWd hCall hq hk hc hd hfk ha (bumpState site u)
      (sI_same u (bumpState site u) rfl rfl rfl hi) hG
  | .skip ks' k, G, hq, .skip hk, .skip hc, hd, .skip hfk, ha, u, hi, hG => by
    simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      skipSites_run_local]
    have hi' := sI_same u (skipState (ks' u.regs) u)
      (IsaWitness.Std.skipState_regs _ _) (skipState_mem _ _) (skipState_tags _ _) hi
    exact (prog_events_eq (p := k) hWd hCall hq hk hc hd hfk ha _ hi'
      (by rw [IsaWitness.Std.skipState_regs]; exact hG)).trans (skipState_events (ks' u.regs) u)
  | .peek f k, G, hq, .peek hk, .peek hc, hd, .peek hfk, ha, u, hi, hG =>
    prog_events_eq hWd hCall (hq _) (hk _) (hc _) (hd _) (hfk _) (ha _) u hi ⟨hG, rfl⟩
  | .test c kt ke, G, ⟨hqt, hqe⟩, .test hst hse, .test hct hce, ⟨hdt, hde⟩,
      .test hft hfe, ⟨hat, hae⟩, u, hi, hG => by
    simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
    cases hc' : c u with
    | true =>
      simp only [↓reduceIte]
      exact prog_events_eq hWd hCall hqt hst hct hdt hft hat u hi ⟨hG, u, rfl, hc'⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact prog_events_eq hWd hCall hqe hse hce hde hfe hae u hi ⟨hG, u, rfl, hc'⟩
  | .choose site gen k, G, hq, .choose hk, .choose hc, ⟨hdraw, hd⟩, .choose hfk, ha, u, hi, hG => by
    obtain ⟨v, hv⟩ := IsaWitness.Std.undef_pure gen hdraw (nextLabel site u) (bumpState site u)
    simp only [Prog.run, Bind.bind, EStateM.bind, IsaWitness.Std.occLabel_run, hv]
    have hi' := sI_same u (bumpState site u) rfl rfl rfl hi
    exact prog_events_eq hWd hCall (hq v) (hk v) (hc v) (hd v) (hfk v) (ha v) _ hi' hG
  | .call a k, G, hq, .call hk, .call hmem hc, hd, .call hfk, ⟨hqa, ha⟩, u, hi, hG => by
    have ⟨hok, herr⟩ := hCall (a u) u (hmem u) hi (hqa u hG)
    simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
    cases hrun : (a u).run u with
    | ok v t =>
      obtain ⟨hnt, hit, hev⟩ := hok v t hrun
      rcases hq with ⟨_, hqk⟩ | hterm
      · exact (prog_events_eq hWd hCall (hqk v) (hk v) (hc v) (hd v) (hfk v) (ha v) t hit
          ⟨u, t, hG, hrun, rfl⟩).trans hev
      · exact absurd (hterm.1 u) hnt
    | error e t =>
      exact herr e t hrun

private theorem call_retry_events {W : Footprint} {r u : State} {ks : List CallKind}
    (hB : DataMemoryBacked r)
    (hM : featureAt r.regs .FEAT_MTE4 = true → featureAt r.regs .FEAT_PAuth2 = true)
    (hWd : W.Pairwise Exception.Disj)
    (hSub : ∀ k ∈ ks, k ∈ retryKinds)
    (hRC : CallKind.pac ∈ ks → Loc.field .RC ∈ W)
    {α : Type} (a : Call α) (hmem : a.kind ∈ ks)
    (hi : ExecInvW W r u) (hQ : CensusEncQV2 u a ∧ IsAddStripPac u a) :
    (∀ v t, a.run u = .ok v t → ¬ PartTakenTerm a ∧ ExecInvW W r t ∧ t.events = u.events) ∧
    (∀ e t, a.run u = .error e t → t.events = u.events) := by
  have hmemR : a.kind ∈ retryKinds := hSub _ hmem
  obtain ⟨hExec, ⟨hSync, hEnc⟩, _⟩ := hi.1.1
  have running : haltedAt u.regs = false := S4Proofs.HaltedOff.haltedAt_of_off hExec.1.off
  cases a with
  | exc e =>
    cases e with
    | branchTargetException va =>
      have hBti : IsaWitness.ModelIface.Step.UserBti.Facts := inferInstance
      obtain ⟨el, rec, entry, t, _, _, same, ctx, quiet, taken, run, _⟩ :=
        hBti.bti_take va u hExec hSync.1 hSync.2.1 hEnc hi.1.1.2.2.2.1
      refine ⟨fun _ _ h => ?_, fun _ t' h => ?_⟩
      · simp only [Call.run, Exc.run] at h; rw [run] at h; cases h
      · simp only [Call.run, Exc.run] at h; rw [run] at h; cases h
        exact (takeException_events _ rec _ _ entry t ctx quiet _ taken).trans same.2.2.2
    | fpAccessTrap el =>
      have hPT : PartTakenQ u (.exc (.fpAccessTrap el)) := hQ.1.1 trivial
      have hroute :
          el = EL1 ∨ (el = EL2 ∧ IsaWitness.Std.SimdAccess.el2At u.regs = true) ∨ el = EL3 := by
        rcases hPT with hp | he
        · rcases hp with rfl | ⟨rfl, h2⟩
          · exact .inl rfl
          · exact .inr (.inl ⟨rfl, h2⟩)
        · rcases he with h3 | h3r
          · exact .inr (.inr h3.1)
          · exact False.elim h3r
      obtain ⟨t, run, hev⟩ := fpAccessTrap_events el u hExec hSync.1 hSync.2.1 hEnc hroute
      refine ⟨fun _ _ h => ?_, fun _ t' h => ?_⟩
      · simp only [Call.run, Exc.run] at h; rw [run] at h; cases h
      · simp only [Call.run, Exc.run] at h; rw [run] at h; cases h; exact hev
    | takeException el rec ret off =>
      have hPT : PartTakenQ u (.exc (.takeException el rec ret off)) := hQ.1.1 trivial
      have cuts : (el = EL1 ∨ el = EL2 ∨ el = EL3) ∧ Regime.haveEL u.regs el = true ∧
          (el = EL2 → IsaWitness.Std.SimdAccess.el2At u.regs = true) ∧
          EntryLivenessKindExt rec.exceptype ∧ rec.pavalid = false := by
        rcases hPT with ⟨target, kind, pa, _⟩ | (⟨rfl, _, kind, pa, _⟩ | ⟨rfl, _, kind, pa, _⟩)
        · rcases target with rfl | ⟨rfl, en⟩
          · exact ⟨.inl rfl, rfl, fun h => absurd h (by decide), kind, pa⟩
          · exact ⟨.inr (.inl rfl), availableEL2 en, fun _ => en, kind, pa⟩
        · exact ⟨.inr (.inr rfl), hExec.2.2.1, fun h => absurd h (by decide), kind, pa⟩
        · exact ⟨.inr (.inr rfl), hExec.2.2.1, fun h => absurd h (by decide), kind, pa⟩
      obtain ⟨he, avail, enabled, kind, pa⟩ := cuts
      have nz : el ≠ EL0 := by rcases he with rfl | rfl | rfl <;> decide
      have same : Drive.Same u u := ⟨rfl, rfl, rfl, rfl⟩
      have route := fun h => routed hExec (enabled h)
      have ctx := Decode.exceptionEntry_ctx_of_available u u same hExec.1.user running
        hExec.2.1 hSync.2.1 el nz avail (fun h => by
          obtain ⟨w, hw⟩ := route h
          exact (EStateM.Result.ok.inj
            ((IsaWitness.Std.Regime.el2Enabled_run u).symm.trans hw)).1)
      have quiet := IsaWitness.ModelIface.Arch.S3El3Traps.catchQuiet_of_off u u hExec.1.off same
      have encNe : u.regs.__ThisInstrEnc ≠ .__T16 := by rw [hEnc]; intro eq; cases eq
      have taken : ∃ t, AArch64_TakeException el rec ret off u =
          .error (.User (.Error_ExceptionTaken ())) t := by
        rcases kind with hk | hk
        · exact IsaWitness.Std.Exception.takeException_el0_taken el rec ret off u ctx quiet
            hExec.1.user.el0 hSync.1 ⟨hk, fun _ => encNe, pa⟩
        · exact IsaWitness.ModelIface.Arch.S3El3Traps.takeException_el0_taken_sveSme
            el rec ret off u ctx quiet hExec.1.user.el0 hSync.1 encNe hk pa
      obtain ⟨t, run⟩ := taken
      refine ⟨fun _ _ h => ?_, fun _ t' h => ?_⟩
      · simp only [Call.run, Exc.run] at h; rw [run] at h; cases h
      · simp only [Call.run, Exc.run] at h; rw [run] at h; cases h
        exact takeException_events el rec ret off u t ctx quiet _ run
    | _ => simp [Call.kind, Exc.kind] at hmemR
  | pac op =>
    have hrc : Loc.field .RC ∈ W := hRC hmem
    have hStep := pacTracked (P := fun _ => True) (Iw := fun _ => True) (E := fun _ => True)
      IsaWitness.Export.C2.cfgAtControlLocal hB hM hWd ⟨hi, trivial⟩ hrc
      (fun _ _ _ _ => trivial)
      (fun t el ht route => by
        have hPE : IsaWitness.ModelIface.Step.UserPacEntry.Facts := inferInstance
        have fr := ht.1.1.1.2.1
        obtain ⟨_, _, out, _, _, _, _, take, _, _⟩ :=
          hPE.pac_take t ht.1.1.1.1 fr.1.1 fr.1.2.1 fr.2 el route
        exact ⟨out, take, trivial⟩)
      (fun t ht code => by
        have fr := ht.1.1.1.2.1
        obtain ⟨_, _, _, out, _, _, _, _, _, take, _⟩ :=
          IsaWitness.ModelIface.Step.S3Undef.pacFail_take t ht.1.1.1.1
            fr.1.1 fr.1.2.1 fr.2 code
        exact ⟨out, take, trivial⟩) op
    have hAS := hQ.2
    cases op with
    | strip addr data =>
      refine ⟨fun v t h => ?_, fun e t h => ?_⟩
      · simp only [IsaWitness.ModelIface.Step.S3DcVa.StepOK, h] at hStep
        exact ⟨(fun hc => by cases hc), hStep.1, strip_events addr data u v t h⟩
      · have hcfg : (Translate.cfgAt u (BitVec.replicateBits (stripHalf addr) 64)).isSome := by
          rw [hi.1.1.2.2.2.2.1]
          exact hB.cfg _
        obtain ⟨v, z, hok⟩ := strip_returns addr data u hExec.1.user.el0
          hExec.1.user.noAArch32Above hExec.1.user.securityEncoding hExec.2 hcfg
        simp only [Call.run, PacOp.run] at h; rw [hok] at h; cases h
    | add k p m =>
      cases k with
      | ia =>
        refine ⟨fun v t h => ?_, fun e t h => addPACIA_err_events hB hM hi running p m h⟩
        simp only [IsaWitness.ModelIface.Step.S3DcVa.StepOK, h] at hStep
        exact ⟨(fun hc => by cases hc), hStep.1, addPACIA_events p m u v t h⟩
      | ib =>
        refine ⟨fun v t h => ?_, fun e t h => addPACIB_err_events hB hM hi running p m h⟩
        simp only [IsaWitness.ModelIface.Step.S3DcVa.StepOK, h] at hStep
        exact ⟨(fun hc => by cases hc), hStep.1, addPACIB_events p m u v t h⟩
      | _ => exact absurd hAS (by simp [IsAddStripPac])
    | _ => exact absurd hAS (by simp [IsAddStripPac])
  | mem c => cases c <;> simp [Call.kind, Mem.Call.kind] at hmemR
  | sys op => cases op <;> simp [Call.kind] at hmemR
  | userSys op => cases op <;> simp [Call.kind] at hmemR
  | defect d => cases d <;> simp [Call.kind] at hmemR
  | _ => simp [Call.kind] at hmemR

private theorem callArgs_isAddStrip_of_noPac {p : Prog} {G : Regs → Prop}
    (h : p.Calls retryKindsNoPac) :
    p.CallArgs IsAddStripPac G := by
  induction p generalizing G with
  | done => trivial
  | raise _ => trivial
  | setRegs _ _ _ ih => exact ih (by cases h; assumption)
  | bump _ _ ih => exact ih (by cases h; assumption)
  | skip _ _ ih => exact ih (by cases h; assumption)
  | peek _ _ ih => exact fun v => ih v (by cases h with | peek hk => exact hk v)
  | choose _ _ _ ih => exact fun v => ih v (by cases h with | choose hk => exact hk v)
  | test _ _ _ iht ihe => cases h with | test ht he => exact ⟨iht ht, ihe he⟩
  | call a k ih =>
    cases h with
    | call hmem hk =>
      refine ⟨fun u _ => ?_, fun v => ih v (hk v)⟩
      have hm := hmem u
      cases ha : a u with
      | pac _ => rw [ha] at hm; simp [Call.kind] at hm
      | _ => simp [IsAddStripPac]

private theorem callArgs_and {Q1 Q2 : ∀ {α : Type}, State → Call α → Prop} {p : Prog}
    {G : Regs → Prop} (h1 : p.CallArgs Q1 G) (h2 : p.CallArgs Q2 G) :
    p.CallArgs (fun u c => Q1 u c ∧ Q2 u c) G := by
  induction p generalizing G with
  | done => trivial
  | raise _ => trivial
  | setRegs _ _ _ ih => exact ih h1 h2
  | bump _ _ ih => exact ih h1 h2
  | skip _ _ ih => exact ih h1 h2
  | peek _ _ ih => exact fun v => ih v (h1 v) (h2 v)
  | choose _ _ _ ih => exact fun v => ih v (h1 v) (h2 v)
  | test _ _ _ iht ihe => exact ⟨iht h1.1 h2.1, ihe h1.2 h2.2⟩
  | call _ _ ih => exact ⟨fun u hG => ⟨h1.1 u hG, h2.1 u hG⟩, fun v => ih v (h1.2 v) (h2.2 v)⟩

private theorem prog_calls_mono {ks1 ks2 : List CallKind} (hsub : ∀ k ∈ ks1, k ∈ ks2) :
    ∀ {p : Prog}, p.Calls ks1 → p.Calls ks2
  | .done, _ => .done
  | .raise _, _ => .raise
  | .setRegs _ _ _, .setRegs h => .setRegs (prog_calls_mono hsub h)
  | .bump _ _, .bump h => .bump (prog_calls_mono hsub h)
  | .skip _ _, .skip h => .skip (prog_calls_mono hsub h)
  | .peek _ _, .peek h => .peek (fun v => prog_calls_mono hsub (h v))
  | .choose _ _ _, .choose h => .choose (fun v => prog_calls_mono hsub (h v))
  | .test _ _ _, .test ht he => .test (prog_calls_mono hsub ht) (prog_calls_mono hsub he)
  | .call _ _, .call hm hk =>
    .call (fun u => hsub _ (hm u)) (fun v => prog_calls_mono hsub (hk v))

private theorem callArgs_decodePrefix {Q : ∀ {α : Type}, State → Call α → Prop}
    (see : Int) (ks : List Nat) {p : Prog} {G : Regs → Prop}
    (h : ∀ G', p.CallArgs Q G') : (Forms.Impl.BtiStep.decodePrefix see ks p).CallArgs Q G := by
  unfold Forms.Impl.BtiStep.decodePrefix
  have hb : ∀ (l : List Nat) (G' : Regs → Prop),
      (Forms.Impl.BtiStep.bumps l p).CallArgs Q G' := by
    intro l
    induction l with
    | nil => intro G'; exact h G'
    | cons k ks ih => intro G'; exact ih G'
  exact hb ks _

private theorem callArgs_eodW {Q : ∀ {α : Type}, State → Call α → Prop}
    (hBti : ∀ u va, Q u (.exc (.branchTargetException va)))
    (bti : Bool) {p : Prog} (h : ∀ G', p.CallArgs Q G') :
    ∀ G', (Forms.Impl.EodCases.eodW bti p).CallArgs Q G' := by
  cases bti with
  | false => intro G'; exact h G'
  | true =>
    intro G'
    simp only [Forms.Impl.EodCases.eodW]
    exact ⟨⟨fun u _ => hBti u _, fun _ => h _⟩, h _⟩

private theorem callArgs_prepareSP {Q : ∀ {α : Type}, State → Call α → Prop}
    {p : Prog} (h : ∀ G', p.CallArgs Q G') :
    ∀ G', (Forms.System.PacAddHint.prepareSP p).CallArgs Q G' := by
  intro G'
  unfold Forms.System.PacAddHint.prepareSP
  exact ⟨fun _ => h _, fun _ => h _⟩

private theorem pacAddHint_isAddStrip (op : BitVec 64 → BitVec 64 → PacOp)
    (hop : ∀ u p m, IsAddStripPac u (.pac (op p m))) (bti : Bool)
    (mode : Option Forms.System.PacHint.Mode) (G : Regs → Prop) :
    (Forms.System.PacAddHint.program op bti mode).CallArgs IsAddStripPac G := by
  unfold Forms.System.PacAddHint.program
  cases mode with
  | none => trivial
  | some m =>
    dsimp only [Option.elim]
    have htail : ∀ G', (Forms.Impl.EodCases.eodW bti
        (Forms.System.PacAddHint.executeProg op m)).CallArgs IsAddStripPac G' :=
      callArgs_eodW (Q := IsAddStripPac) (fun _ _ => trivial) bti (fun G' => by
        unfold Forms.System.PacAddHint.executeProg
        cases m <;> simp [Forms.IntegerPac.RegisterPac.output, Forms.Impl.LdstKit.setX,
          Prog.CallArgs, hop])
    split
    · exact callArgs_prepareSP htail G
    · exact htail G

private theorem pacia_hint_isAddStrip {real : Type} [SailReal real]
    (cs : Case Forms.System.PaciaHint.data.Fields)
    (hc : cs ∈ Forms.System.PaciaHint.data.cases)
    (x : Forms.System.PaciaHint.data.Fields) :
    (cs.prog real x).CallArgs IsAddStripPac (fun _ => True) := by
  change cs ∈ [Forms.Impl.EodCases.caseB Forms.System.PaciaHint.program
      Forms.System.PaciaHint.form.seeIndex [] false,
    Forms.Impl.EodCases.caseB Forms.System.PaciaHint.program
      Forms.System.PaciaHint.form.seeIndex [] true] at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact callArgs_decodePrefix _ _ fun _ =>
      pacAddHint_isAddStrip Forms.IntegerPac.Pacia.operation (fun _ _ _ => trivial) _ _ _
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact callArgs_decodePrefix _ _ fun _ =>
        pacAddHint_isAddStrip Forms.IntegerPac.Pacia.operation (fun _ _ _ => trivial) _ _ _
    · cases hc

private theorem pacib_hint_isAddStrip {real : Type} [SailReal real]
    (cs : Case Forms.System.PacibHint.data.Fields)
    (hc : cs ∈ Forms.System.PacibHint.data.cases)
    (x : Forms.System.PacibHint.data.Fields) :
    (cs.prog real x).CallArgs IsAddStripPac (fun _ => True) := by
  change cs ∈ [Forms.Impl.EodCases.caseB Forms.System.PacibHint.program
      Forms.System.PacibHint.form.seeIndex [] false,
    Forms.Impl.EodCases.caseB Forms.System.PacibHint.program
      Forms.System.PacibHint.form.seeIndex [] true] at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact callArgs_decodePrefix _ _ fun _ =>
      pacAddHint_isAddStrip Forms.IntegerPac.Pacib.operation (fun _ _ _ => trivial) _ _ _
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact callArgs_decodePrefix _ _ fun _ =>
        pacAddHint_isAddStrip Forms.IntegerPac.Pacib.operation (fun _ _ _ => trivial) _ _ _
    · cases hc

private theorem xpac_exec_isAddStrip (x : Forms.System.XpacHint.data.Fields) (G : Regs → Prop) :
    (Forms.System.XpacHint.exec.prog x).CallArgs IsAddStripPac G := by
  change (Prog.test (fun s => featureAt s.regs .FEAT_PAuth)
    Forms.System.XpacHint.resultProg .done).CallArgs IsAddStripPac G
  simp [Forms.System.XpacHint.resultProg,
    Forms.IntegerPac.RegisterPac.output, Forms.Impl.LdstKit.setX,
    Prog.CallArgs, IsAddStripPac]

private theorem xpac_hint_isAddStrip {real : Type} [SailReal real]
    (cs : Case Forms.System.XpacHint.data.Fields)
    (hc : cs ∈ Forms.System.XpacHint.data.cases)
    (x : Forms.System.XpacHint.data.Fields) :
    (cs.prog real x).CallArgs IsAddStripPac (fun _ => True) := by
  change cs ∈ [Forms.Impl.BtiStep.caseOff Forms.System.XpacHint.exec
      Forms.System.XpacHint.form.seeIndex [],
    Forms.Impl.BtiStep.caseOn Forms.System.XpacHint.exec
      Forms.System.XpacHint.form.seeIndex []] at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact callArgs_decodePrefix _ _ fun G' => xpac_exec_isAddStrip x G'
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact callArgs_decodePrefix _ _ fun G' =>
        ⟨⟨fun _ _ => trivial, fun _ => xpac_exec_isAddStrip x _⟩, xpac_exec_isAddStrip x _⟩
    · cases hc

private theorem five_targets_ok {real : Type} [SailReal real] [SailReal.Laws real]
    (d : DecodedForm fullInventory) (hmem : d.form ∈ retryTargets5)
    (cs : Case d.witness.spec.Fields) (hc : cs ∈ d.witness.spec.cases) :
    ∃ ks : List CallKind,
      (∀ k ∈ ks, k ∈ retryKinds) ∧
      (cs.prog real d.fields).Calls ks ∧
      (cs.prog real d.fields).CallArgs IsAddStripPac (fun _ => True) ∧
      (CallKind.pac ∈ ks → Loc.field .RC ∈ censusWritesFp d.witness) ∧
      (censusWritesFp d.witness).Pairwise Exception.Disj ∧
      (cs.prog real d.fields).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm ∧
      ProgSetsSatI (CensusSet (censusWritesFp d.witness)) (cs.prog real d.fields) ∧
      (cs.prog real d.fields).DrawsSafe ∧
      (cs.prog real d.fields).FramesOK ∧
      (cs.prog real d.fields).CallArgs @CensusEncQV2 (fun _ => True) ∧
      Loc.bInt .SEE ∈ censusWritesFp d.witness := by
  simp only [retryTargets5, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases d with ⟨f, W, hw, fields⟩
  dsimp only at hmem hc ⊢
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · let hv := fullInstance.valid _ Forms.VectorLogical.FmovHalfImmediate.data rfl
    have hW : W = hv.toWitness := Option.some.inj (hw.symm.trans rfl)
    subst hW
    have hfp := IsaWitness.Forms.Export.CensusFull.fullData_censusFpOK _ _ rfl hv
    have hcalls : (cs.prog real fields).Calls retryKindsNoPac :=
      prog_calls_mono (by decide) (hv.calls_ok cs hc real fields)
    exact ⟨retryKindsNoPac, by decide, hcalls, callArgs_isAddStrip_of_noPac hcalls,
      fun h => by simp [retryKindsNoPac] at h, hfp.2.2.2.1, hv.viewQuiet_ok cs hc real fields,
      hfp.1 real cs hc fields, hv.drawsSafe_ok cs hc real fields, hv.framesOk cs hc real fields,
      hv.callArgs_ok cs hc real fields, by decide⟩
  · let hv := fullInstance.valid _ Forms.System.PaciaHint.data rfl
    have hW : W = hv.toWitness := Option.some.inj (hw.symm.trans rfl)
    subst hW
    have hfp := IsaWitness.Forms.Export.CensusFull.fullData_censusFpOK _ _ rfl hv
    exact ⟨retryKinds, fun _ h => h, prog_calls_mono (by decide) (hv.calls_ok cs hc real fields),
      pacia_hint_isAddStrip cs hc fields, fun _ => by decide, hfp.2.2.2.1,
      hv.viewQuiet_ok cs hc real fields, hfp.1 real cs hc fields,
      hv.drawsSafe_ok cs hc real fields, hv.framesOk cs hc real fields,
      hv.callArgs_ok cs hc real fields, by decide⟩
  · let hv := fullInstance.valid _ Forms.System.PacibHint.data rfl
    have hW : W = hv.toWitness := Option.some.inj (hw.symm.trans rfl)
    subst hW
    have hfp := IsaWitness.Forms.Export.CensusFull.fullData_censusFpOK _ _ rfl hv
    exact ⟨retryKinds, fun _ h => h, prog_calls_mono (by decide) (hv.calls_ok cs hc real fields),
      pacib_hint_isAddStrip cs hc fields, fun _ => by decide, hfp.2.2.2.1,
      hv.viewQuiet_ok cs hc real fields, hfp.1 real cs hc fields,
      hv.drawsSafe_ok cs hc real fields, hv.framesOk cs hc real fields,
      hv.callArgs_ok cs hc real fields, by decide⟩
  · let hv := fullInstance.valid _ Forms.FlagManipulate.Xaflag.data rfl
    have hW : W = hv.toWitness := Option.some.inj (hw.symm.trans rfl)
    subst hW
    have hfp := IsaWitness.Forms.Export.CensusFull.fullData_censusFpOK _ _ rfl hv
    have hcalls : (cs.prog real fields).Calls retryKindsNoPac :=
      prog_calls_mono (by decide) (hv.calls_ok cs hc real fields)
    exact ⟨retryKindsNoPac, by decide, hcalls, callArgs_isAddStrip_of_noPac hcalls,
      fun h => by simp [retryKindsNoPac] at h, hfp.2.2.2.1, hv.viewQuiet_ok cs hc real fields,
      hfp.1 real cs hc fields, hv.drawsSafe_ok cs hc real fields, hv.framesOk cs hc real fields,
      hv.callArgs_ok cs hc real fields, by decide⟩
  · let hv := fullInstance.valid _ Forms.System.XpacHint.data rfl
    have hW : W = hv.toWitness := Option.some.inj (hw.symm.trans rfl)
    subst hW
    have hfp := IsaWitness.Forms.Export.CensusFull.fullData_censusFpOK _ _ rfl hv
    exact ⟨retryKinds, fun _ h => h, prog_calls_mono (by decide) (hv.calls_ok cs hc real fields),
      xpac_hint_isAddStrip cs hc fields, fun _ => by decide, hfp.2.2.2.1,
      hv.viewQuiet_ok cs hc real fields, hfp.1 real cs hc fields,
      hv.drawsSafe_ok cs hc real fields, hv.framesOk cs hc real fields,
      hv.callArgs_ok cs hc real fields, by decide⟩

private theorem execInvW_of_seeBumps {W : Footprint} {x r : State} {k : Int} {ks : List Nat}
    (hWd : W.Pairwise Exception.Disj) (hSee : Loc.bInt .SEE ∈ W)
    (hx : ExecInv x x)
    (hr : r = Std.BtiStep.bumpsState ks { x with regs := Register.SEE.set k x.regs }) :
    ExecInvW W x r := by
  let s1 : State := { x with regs := Register.SEE.set k x.regs }
  have hdis : ∀ l ∈ Exception.Iesb.entryReadLocs, ∀ l' ∈ [Loc.bInt .SEE],
      LocAlg.overlap l l' = false := by
    intro l hl l' hl'
    simp only [List.mem_singleton] at hl'; subst hl'
    have h := List.all_eq_true.1
      (by decide +kernel : Exception.Iesb.entryReadLocs.all
        (fun a => !LocAlg.overlap a (Loc.bInt .SEE)) = true) l hl
    simpa [Bool.not_eq_true'] using h
  have hset : CensusSet W (fun _ => Register.SEE.set k) [Loc.bInt .SEE] :=
    ⟨fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact hSee,
     .inl (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; decide)⟩
  have hfr : ∀ _ : State, Footprint.Frames [Loc.bInt .SEE] (Register.SEE.set k) := by
    intro _ a
    change { a with bank_Int :=
      (a.bank_Int.set Bank_Int.SEE k).set Bank_Int.SEE (a.bank_Int Bank_Int.SEE) } = a
    have hbank :
        (a.bank_Int.set Bank_Int.SEE k).set Bank_Int.SEE (a.bank_Int Bank_Int.SEE) =
          a.bank_Int := by
      funext j; cases j <;> rfl
    rw [hbank]
  have hRestSelf : Footprint.restore W x.regs x.regs = x.regs := by
    have go : ∀ (l : Footprint), Footprint.restore l x.regs x.regs = x.regs := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih => simp only [Footprint.restore, List.foldl_cons, LocAlg.copy_self]; exact ih
    exact go W
  have hiX : ExecInvW W x x := ⟨hx, hRestSelf⟩
  have hi1 : ExecInvW W x s1 := execInvW_setRegs hWd (fun _ => Register.SEE.set k) [Loc.bInt .SEE]
    hset hdis hfr hiX
  obtain ⟨hrr, hrm, hrt, _⟩ := bumpsState_same ks s1
  rw [hr]
  exact sI_same s1 (Std.BtiStep.bumpsState ks s1) hrr hrm hrt hi1

/-- **User Lane L2 (`#131` `RetryQuietJoin`)**: full-inventory retry path with empty V3 data trace,
discharged over all 785 forms of `fullInventory` with zero `prog`, `hNil`, or `Facts` hypotheses. -/
theorem retryPath_fullInventory_noDataV3 {real : Type} [SailReal real] [SailReal.Laws real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory fullInventory s c acc)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wr : WitnessedRetry fullInventory s c acc)
    {f x r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (reach : ReachExec s f x drawn w) {d : DecodedForm fullInventory}
    (hd : classify fullInventory w = some d)
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases)
    (ctx : cs.ctx.Holds x.regs) {e : exception}
    (hrun : (cs.prog real d.fields).run x = .error (.User e) r)
    (see : IsSEE e = true) (ok : btiFault r = false) :
    let t := resultState ((__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r)
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have hRI := facts.reachExec_execInv H reach
  obtain ⟨⟨ks, hrEq⟩, hTargets⟩ := raiser_shape_and_target hd hc hrun see
  have hMx : featureAt x.regs .FEAT_MTE4 = true → featureAt x.regs .FEAT_PAuth2 = true := by
    intro h4
    have h4s : featureAt s.regs .FEAT_MTE4 = true := by simpa [featureAt, hRI.2.2.2] using h4
    simpa [featureAt, hRI.2.2.2] using H.mte4PAuth2 h4s
  refine retryPath_noDataV3 (inv := fullInventory) IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr H host wr reach hd hc ctx hrun see ok ?_
  intro d' cs' cl hc' _ _
  apply noDataV3_of_events_eq
  have hmem5 : d'.form ∈ retryTargets5 := hTargets d' cl
  obtain ⟨ks', hsub, hcalls, hAS, hRC, hW, hVQ, hCS, hDS, hFr, hCA, hSee⟩ :=
    five_targets_ok (real := real) d' hmem5 cs' hc'
  have hiR : ExecInvW (censusWritesFp d'.witness) x r :=
    execInvW_of_seeBumps hW hSee hRI.1 hrEq
  exact prog_events_eq hW
    (fun a u hm hi hq => call_retry_events hRI.2.1 hMx hW hsub hRC a hm hi hq)
    hVQ hCS hcalls hDS hFr (callArgs_and hCA hAS) r hiR trivial

end CertiFFI.Card.Execution.Release.Export.RetryQuietFull
end
