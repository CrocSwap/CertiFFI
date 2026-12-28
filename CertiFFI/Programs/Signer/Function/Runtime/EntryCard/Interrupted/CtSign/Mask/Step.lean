/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.MoveKeeps
public import CertiFFI.Card.Walk.SystemCount

/-! One user cycle keeps `PSTATE.I` and the feature table: for every word whose forms do not write them,
and for the five system words of the signing envelope. -/

open IsaWitness.Release.Export.S3RebuildCfg (avoidLocs_sub rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (case_transfer hfw_of_fetch kit_hend_of site_bti)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (callOkUnder_scallPT hk_exc scallPT)
open IsaWitness.Release.Export.ExcCallOk (ExcCtx excCallOk_bti excCallOk_fp excCallOk_spAlign excCallOk_takeException excCtx_of)
open IsaWitness.Release.Export.GcsCallsPT (gcsPopPT_user gcsPushPT_user profilePT_user)
open IsaWitness.Release.Export.MemReadCallOk (memReadP_callOkUnder_userPcall memRead_callOkUnder_userPcall)
open IsaWitness.Release.Export.MemWriteCallOk (memWritePO_callOkUnder_userPcall memWriteP_callOkUnder_userPcall memWrite_callOkUnder_userPcall)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full formAvoidsOkPL_of_checkL form_mem_filter reachFetchHyp writesOkL)
open IsaWitness.Release.Export.Walk (candidates pathCalls)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Forms.System.Missing11
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne (iLocs iAvoid iSub iReach iEnd)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

/-- What a cycle keeps: the interrupt mask bit, which is one of the conditions for taking an interrupt,
and the feature table, because the system words need it at each step. -/
abbrev Keeps (s t : State) : Prop :=
  t.regs.PSTATE.I = s.regs.PSTATE.I ∧ t.regs.FeatureImpl = s.regs.FeatureImpl

theorem Keeps.refl (s : State) : Keeps s s := ⟨rfl, rfl⟩
theorem Keeps.trans {s t u : State} (h : Keeps s t) (k : Keeps t u) : Keeps s u :=
  ⟨k.1.trans h.1, k.2.trans h.2⟩

/-- The three features of the system words. -/
structure Features (s : State) : Prop where
  dit : featureAt s.regs .FEAT_DIT = true
  ssbs : featureAt s.regs .FEAT_SSBS = true
  sb : featureAt s.regs .FEAT_SB = true

theorem Features.keep {s t : State} (f : Features s) (h : Keeps s t) : Features t := by
  obtain ⟨a, b, c⟩ := f
  constructor <;> unfold featureAt at * <;> rw [h.2] <;> assumption

/-- Every successful machine cycle that starts at a cursor with word `w` and ends at EL0 keeps the mask.
It is the cycle a path records; no `CycleOutcome` is assumed. -/
def WordKeeps (w : BitVec 32) : Prop :=
  ∀ ⦃code : CertiFFI.Card.Walk.Text⦄ ⦃s t : State⦄ ⦃pc : BitVec 64⦄, Cursor code s pc w → Features s →
    (__TopLevel (real := Rat) () : SailM Unit) (seeReset s) = .ok () t → t.regs.PSTATE.EL = 0#2 →
    Keeps s t

theorem agree_keeps {s t : State} (h : Agree iLocs s.regs t.regs) : Keeps s t := by
  refine ⟨(IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .I (List.mem_append_right _ (by simp))).symm, ?_⟩
  have hm : Loc.field .FeatureImpl ∈ rebuildLocs := by decide
  have eq := congrArg (fun q : Regs => q.FeatureImpl)
    (h (.field .FeatureImpl) (List.mem_append_left _ hm))
  simpa [Loc.copy] using eq.symm

/-- The closed check for an ordinary word. -/
def ordinary (w : BitVec 32) : Bool :=
  (writesOkL iAvoid w && (candidates w).all fun f =>
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k => decide (k ∈ pathCalls)) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w

open IsaWitness.Std.Mem.CallFootprintOk IsaWitness.Release.Export.MemReadCallOk IsaWitness.Release.Export.MemWriteCallOk in
private theorem readSafe : ∀ y ∈ memReadOkWrites15, ∀ l ∈ iAvoid, y.overlaps l = false := by
  decide +kernel

private theorem profileSafe : ∀ y ∈ IsaWitness.Release.Export.ProfileCallOk.profileWs, ∀ l ∈ iAvoid, y.overlaps l = false := by
  decide +kernel

open IsaWitness.Std.Mem.CallFootprintOk IsaWitness.Release.Export.GcsCallsPT IsaWitness.Release.Export.ProfileCallOk IsaWitness.Release.Export.MemReadCallOk IsaWitness.Release.Export.MemWriteCallOk IsaWitness.Release.Export.ExcCallOk in
/-- As `ChecksFor.avoids`, for the list with `PSTATE.I`. -/
theorem ordinary_avoids {w : BitVec 32} (ok : ordinary w = true) :
    FormAvoidsOkPL @scallPT userPcall fullInventory iAvoid w := by
  simp only [ordinary, Bool.and_eq_true] at ok
  refine formAvoidsOkPL_of_checkL ok.1.1 ?_
  intro d hd k hk
  have hc := List.all_eq_true.mp ok.1.2 d.form (form_mem_filter hd)
  rw [d.inInv] at hc
  have h : k ∈ pathCalls := of_decide_eq_true (List.all_eq_true.mp hc k hk)
  have ctx : ∀ s, userPcall s → ExcCtx s :=
    fun _ h => excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  simp only [pathCalls, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_bti _ _ ctx)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_spAlign _ _ ctx)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_fp _ _ ctx fun _ _ h => h)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_takeException _ _ ctx fun _ _ h => h)), by simp⟩
  · exact ⟨_, .inr profilePT_user, profileSafe⟩
  · exact ⟨[], .inr gcsPopPT_user, by simp⟩
  · exact ⟨[], .inr gcsPushPT_user, by simp⟩
  · exact ⟨_, .inr (memRead_callOkUnder_userPcall _), readSafe⟩
  · exact ⟨_, .inr (memReadP_callOkUnder_userPcall _), readSafe⟩
  · exact ⟨_, .inr (memWrite_callOkUnder_userPcall _), readSafe⟩
  · exact ⟨_, .inr (memWriteP_callOkUnder_userPcall _), readSafe⟩
  · exact ⟨_, .inr (memWritePO_callOkUnder_userPcall _), readSafe⟩

/-- The word of a ready state is the fetched one. -/
theorem fetched {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) :
    fetchWord? (seeReset s) (seeReset s).regs._PC = some w ∧
      IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) := by
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  have hIn : InScope (seeReset s) (seeReset s).regs._PC acc c := by cases H.tr <;> assumption
  have al : (seeReset s).regs._PC.toNat % 4 = 0 := by
    change s.regs._PC.toNat % 4 = 0; rw [r.atPC]; exact r.aligned
  obtain ⟨b0, b1, b2, b3, eq, code⟩ := r.code
  refine ⟨?_, ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, al,
    H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩⟩
  change fetchWord? (seeReset s) s.regs._PC = some w
  rw [r.atPC, ← eq]
  exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code

theorem ordinary_keeps {w : BitVec 32} (ok : ordinary w = true) : WordKeeps w := by
  intro code s t pc cur _ hrun hel
  haveI := IsaWitness.Export.S3Fetch.facts
  obtain ⟨fw, sc⟩ := fetched cur.ready
  obtain ⟨c, a, f, B⟩ := cur.ready.start
  have nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true := by
    simp only [ordinary, Bool.and_eq_true] at ok; exact ok.2
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have cyc : UserCycle Rat fullInventory s t :=
    IsaWitness.Release.Export.CardJoinKit.userCycle_of_run I₀ rfl H B.hcs B.hWR B.hRS w fw sc nr hrun hel
  have ag : Agree iLocs (seeReset s).regs t.regs :=
    IsaWitness.Release.Export.TwoRunCycleKeep.cycle_keeps_outside iReach iEnd B
      (fun l hl => List.mem_append_left _ (avoidLocs_sub l hl)) iSub (ordinary_avoids ok) cyc
  exact (agree_keeps (s := seeReset s) ag : Keeps (seeReset s) t)

/-- A word whose cases all succeed and leave the mask and the features alone. The end state `t` is
the given one, not a chosen one. -/
theorem run_keeps {s t : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    (hrun : ∀ sF sX drawn (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
      ReachExec (seeReset s) sF sX drawn w → classify fullInventory w = some d →
      cs ∈ d.witness.spec.cases →
      ∃ u, (cs.prog Rat d.fields).run sX = .ok () u ∧ Keeps sX u)
    (top : (__TopLevel (real := Rat) () : SailM Unit) (seeReset s) = .ok () t)
    (hel : t.regs.PSTATE.EL = 0#2) : Keeps s t := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨fw, sc⟩ := fetched r
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have cyc : UserCycle Rat fullInventory s t := by
    obtain ⟨-, t', htop, hout, -⟩ := s3ClassifiedScopedV2_proved
      (canon := IsaWitness.Forms.Export.Inventory.canon I₀ rfl) Rat fullInventory (seeReset s) c acc
      H B.hcs B.hWR B.hRS
    rw [htop] at top
    cases top
    rcases hout with hco | ⟨sF, sX, drawn, w', d, cs, e, s1', e', tE, reach, cl, hc, _, hrun', _⟩
    · exact (IsaWitness.Release.Export.CardCycle.el0_iff_userCycle htop hco).2 hel
    · exfalso
      have hw0 : w' = w := by
        obtain ⟨s4, hRF, hF, -⟩ := reach
        obtain ⟨sF', h⟩ := IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hRF fw sc
        rw [h] at hF; cases hF; rfl
      subst hw0
      obtain ⟨u, hok, _⟩ := hrun sF sX drawn d cs reach cl hc
      rw [hok] at hrun'; cases hrun'
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hfw := hfw_of_fetch B.hfetch
  obtain ⟨_, houtC, hnexc, _⟩ := cyc
  cases houtC with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw' : w' = w := hfw w' sFetch hfetch
    subst w'
    obtain ⟨sF, drawn, hre⟩ := hexec
    have ha := hend sX sExec sMid d cs hform ⟨sF, drawn, hre⟩
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd', rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨u, hok, kept⟩ := hrun sF sExec drawn d cs hre hd' hcs
      have hmid' : (cs.prog Rat d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'; cases hmid'
      have last := ha hok
      have a1 : Agree iLocs (seeReset s).regs sExec.regs :=
        InstrFrame.reachExec_agree iReach hS4 (reachFetchHyp H) hre
      have a3 : Agree iLocs sMid.regs t.regs := fun l hl => last l (iEnd l hl) l (by simp)
      have k1 : Keeps s sExec := (agree_keeps (s := seeReset s) a1 : Keeps (seeReset s) sExec)
      have k3 : Keeps sMid t := agree_keeps a3
      exact (k1.trans kept).trans k3
    · obtain ⟨u, hok, _⟩ := hrun sF sX drawn d0 c0' hre hd0 hc0'
      rw [hok] at herr; cases herr

theorem reach_feat {canon : InventoryWitnesses} {u sX : State} {sF : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon fullInventory u c acc) (hre : ReachExec u sF sX drawn w) :
    sX.regs.FeatureImpl = u.regs.FeatureImpl :=
  (agree_keeps (InstrFrame.reachExec_agree iReach IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp H) hre)).2

open IsaWitness.Forms.Impl.Forms in
/-- The five system words of the envelope, each with any operand. -/
theorem system_keeps (op : CertiFFI.Card.Walk.SysOp) (cf : classifyForm op.word = some op.form) : WordKeeps op.word := by
  intro code s t pc cur feat top hel
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.missingSysStep_inst
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have bt := cur.bt
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  refine run_keeps cur.ready (fun sF sX drawn d cs hre hcl hcs => ?_) top hel
  have hInv := (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp B.H) hre B.H.memCfg).2.2.2
  cases op with
  | sb =>
    have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ System.Sb.data rfl _ cf () rfl
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix System.Sb.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b
          ((IsaWitness.Forms.Impl.FeatureProgram.wrap .FEAT_SB
            (System.callBody fun _ => Call.barrier (.Barrier_SB ()))).prog ())))
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact ⟨false, rfl⟩
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact ⟨true, rfl⟩
          · cases hc2)
      d hcl cs hcs
    obtain ⟨b, hp⟩ := hshape
    rw [hp]
    have hbt := site_bti hS4 System.Sb.form.seeIndex B.H hre bt
    have hfeat : featureAt sX.regs .FEAT_SB = true := by
      unfold featureAt; rw [reach_feat B.H hre]; exact feat.sb
    exact ⟨_, KitEnvelopeSys.sb_run b sX hbt hfeat, rfl, rfl⟩
  | readDit rt =>
    have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ Mrs.data rfl _ cf
      ⟨1, 3, 4, 2, 5, rt⟩ rfl
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix Mrs.form.seeIndex []
        (Mrs.body b ⟨1, 3, 4, 2, 5, rt⟩))
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact ⟨false, rfl⟩
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact ⟨true, rfl⟩
          · cases hc2)
      d hcl cs hcs
    obtain ⟨b, hp⟩ := hshape
    rw [hp]
    have hbt := site_bti hS4 Mrs.form.seeIndex B.H hre bt
    refine ⟨_, KitEnvelopeSys.mrs_dit_run rt b sX hbt hInv.1.1.2.1.1.2.1 hInv.1.1.1.1.user.el0, ?_, ?_⟩ <;>
      · unfold AddSubShift.writeX64; split <;> rfl
  | writeDit rt =>
    have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ Msr.data rfl _ cf
      ⟨1, 3, 4, 2, 5, rt⟩ rfl
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix Msr.form.seeIndex []
        (Msr.body b ⟨1, 3, 4, 2, 5, rt⟩))
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact ⟨false, rfl⟩
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact ⟨true, rfl⟩
          · cases hc2)
      d hcl cs hcs
    obtain ⟨b, hp⟩ := hshape
    rw [hp]
    have hbt := site_bti hS4 Msr.form.seeIndex B.H hre bt
    exact ⟨_, KitEnvelopeSys.msr_dit_run rt b sX hbt hInv.1.1.2.1.1.2.1 hInv.1.1.1.1.user, rfl, rfl⟩
  | setDit crm =>
    have hok : ∀ a : BitVec 4, MsrImmediate.rawEncode ⟨3, a, 2⟩ ≠ 0xD500405F#32 ∧
        MsrImmediate.rawEncode ⟨3, a, 2⟩ ≠ 0xD500401F#32 := by decide
    let y : MsrImmediate.Fields := ⟨⟨3, crm, 2⟩, hok crm⟩
    have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ MsrImmediate.data rfl _ cf y rfl
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix MsrImmediate.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (MsrImmediate.complete y)))
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, MsrImmediate.body, MsrImmediate.routingError, y]⟩
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, MsrImmediate.body, MsrImmediate.routingError, y]⟩
          · cases hc2)
      d hcl cs hcs
    obtain ⟨b, hp⟩ := hshape
    rw [hp]
    have hbt := site_bti hS4 MsrImmediate.form.seeIndex B.H hre bt
    have hfeat : featureAt sX.regs .FEAT_DIT = true := by
      unfold featureAt; rw [reach_feat B.H hre]; exact feat.dit
    exact ⟨_, KitEnvelopeSys.msr_imm_dit_run crm (hok crm) b sX hbt hInv.1.1.2.1.1.2.1 hfeat, rfl, rfl⟩
  | setSsbs crm =>
    have hok : ∀ a : BitVec 4, MsrImmediate.rawEncode ⟨3, a, 1⟩ ≠ 0xD500405F#32 ∧
        MsrImmediate.rawEncode ⟨3, a, 1⟩ ≠ 0xD500401F#32 := by decide
    let y : MsrImmediate.Fields := ⟨⟨3, crm, 1⟩, hok crm⟩
    have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ MsrImmediate.data rfl _ cf y rfl
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix MsrImmediate.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (MsrImmediate.complete y)))
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, MsrImmediate.body, MsrImmediate.routingError, y]⟩
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, MsrImmediate.body, MsrImmediate.routingError, y]⟩
          · cases hc2)
      d hcl cs hcs
    obtain ⟨b, hp⟩ := hshape
    rw [hp]
    have hbt := site_bti hS4 MsrImmediate.form.seeIndex B.H hre bt
    have hfeat : featureAt sX.regs .FEAT_SSBS = true := by
      unfold featureAt; rw [reach_feat B.H hre]; exact feat.ssbs
    exact ⟨_, KitEnvelopeSys.msr_imm_ssbs_run crm (hok crm) b sX hbt hInv.1.1.2.1.1.2.1 hfeat, rfl, rfl⟩

/-- The system words that occur in the signer. -/
def systemOps : List CertiFFI.Card.Walk.SysOp := [.readDit 16, .setDit 1, .setSsbs 0, .setSsbs 1, .sb, .writeDit 16]

theorem systemOps_forms : ∀ op ∈ systemOps, classifyForm op.word = some op.form := by decide +kernel

/-- The closed check for one word of the text. -/
def wordOk (w : BitVec 32) : Bool := systemOps.any (fun op => op.word == w) || ordinary w

theorem wordOk_keeps {w : BitVec 32} (ok : wordOk w = true) : WordKeeps w := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · obtain ⟨op, mem, eq⟩ := List.any_eq_true.mp h
    exact eq_of_beq eq ▸ system_keeps op (systemOps_forms op mem)
  · exact ordinary_keeps h

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
