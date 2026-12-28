/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Frames
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroCert
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmovPrefix
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmovCensus

/-! Preservation of the translation and decode environment at the scalar conditional move. -/

open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmov
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (WalkBaseM)
open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtScCmovBlocks
open CT0ScIsZero (Setup zeroStep extraFor AuthorityFor PairSource ImageAt physicalOfImageAt authorityFor_cursor same_run sourceOfRead unsnoc)
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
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


open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Frames
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open IsaWitness.Std.UserView
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000



open CertiFFI.Card.Walk.Site
open IsaWitness.Forms.Impl.Forms.LoadStore
open CtScCmov

theorem storeSiteBase {E : Env} {s : State} {pc : BitVec 64} {w : BitVec 32} {x : StpOffset.Fields}
    (cur : Cursor E.code s pc w) (sp : OpStep.stackOK s.regs.SP_EL0 x.Rn)
    (wr : WriteNormalOK E s (pairVa x s) 16)
    (al : Mem.Store.isAligned (pairVa x s) 8 = true) :
    siteStpOffHalf w x (seeReset s) := by
  obtain ⟨c, a, f, B⟩ := cur.ready.start
  have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn (seeReset s).regs + StpOffset.offset x = pairVa x s := by
    unfold pairVa seeReset
    rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see]
  refine siteStpOffHalf_of_view (inv := fullInventory) IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr w x B.H cur.bt cur.sep sp ?_ ?_ ?_ ?_
  · rw [hva]; exact wr.access.wr
  · rw [hva]; exact wr.normal
  · rw [hva]; exact al
  · rw [hva]; exact wr.access.low

theorem storeSite {E : Env} {s : State} {pc : BitVec 64} {w : BitVec 32} {x : StpOffset.Fields}
    (cur : Cursor E.code s pc w) (rn : x.Rn.toNat ≠ 31)
    (wr : WriteNormalOK E s (pairVa x s) 16)
    (al : Mem.Store.isAligned (pairVa x s) 8 = true) :
    siteStpOffHalf w x (seeReset s) :=
  storeSiteBase cur (fun h => False.elim (rn h)) wr al

structure Entry (E : Env) (base retPC : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (a : State) : Prop where
  start : Start E base retPC a
  setup : Setup r0 (seeReset a)
  dest : a.regs.gpr[0].toNat % 8 = 0
  src : a.regs.gpr[1].toNat % 8 = 0
  image : ImageAt sec (pcAt base) count (seeReset a)

/-- Every instruction before the return leaves the branch type alone. -/
theorem continuesAt (k : Nat) (hk : k < 21) : CertiFFI.Card.Walk.Continues (words k) :=
  CertiFFI.Card.Walk.OpStep.continues_of_ok (List.all_eq_true.mp
    (show (List.range 21).all (fun k => CertiFFI.Card.Walk.OpStep.wordContinuesOk (words k)) = true by decide +kernel)
    k (List.mem_range.mpr hk))

theorem prefixSetup {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base)
    {r0 : Regs} {sec : Nat → Prop} {a s : State} (h : Entry E base retPC sec r0 a)
    {k : Nat} (hk : k < 22) (run : RunG (UserCycle Rat fullInventory) k a s) :
    Setup r0 (seeReset s) := by
  induction k generalizing s with
  | zero => cases run; exact h.setup
  | succ k ih =>
    obtain ⟨u, front, last⟩ := unsnoc run
    have hu := ih (by omega) front
    obtain ⟨_, cur, pairs, stores⟩ := prefixFacts good det code (show k < 22 by omega)
      h.start h.dest h.src front
    by_cases hl : load k
    · obtain ⟨_, lo, hi, view⟩ := pairs hl
      have av := memAvoid k (by unfold load at hl; omega)
      have drop := IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av
      have ag : Agree g4Locs (seeReset u).regs s.regs := by
        apply pairAgree (x := fields k) (lo := lo) (hi := hi) cur.ready _ _ _ last
        all_goals rcases hl with rfl | rfl | rfl | rfl
        all_goals first | decide +kernel | exact ⟨by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, drop, cur.bt, fun e => by revert e; simp [fields, CT0ReadLeaf.fields,
            listing, operands], view⟩
      exact hu.step cur.ready drop last (walkStep cur.ready av (fun _ h => h) ag last hu.walk)
        (zeroStep cur.ready (continuesAt k (by omega)) last)
    by_cases hs : store k
    · obtain ⟨wr, al, _⟩ := stores hs
      have av := memAvoid k (by unfold store at hs; omega)
      have rn : (storeFields k).Rn.toNat ≠ 31 := by rcases hs with rfl|rfl <;> decide +kernel
      have site := storeSite cur rn wr al
      have ag : Agree g4Locs (seeReset u).regs s.regs := by
        refine storeAgree cur.ready ?_ ?_ ?_ ?_ site last
        all_goals rcases hs with rfl|rfl <;> decide +kernel
      exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) last
        (walkStep cur.ready av (fun _ h => h) ag last hu.walk)
        (zeroStep cur.ready (continuesAt k (by omega)) last)
    · have av := regAvoid k (by unfold store at hs; unfold load at hl; omega)
      exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) last
        (walkRegStep cur.ready av last hu.walk)
        (zeroStep cur.ready (continuesAt k (by omega)) last)

theorem authority {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base) {r0 : Regs} {sec : Nat → Prop}
    {k : Nat} (hk : k < count) {s : State}
    (reach : reached (Entry E base retPC sec r0) k s) :
    AuthorityFor sec r0 mask (words k) (extra r0 sec k) s ∧
    (store k → siteStpOffHalf (words k) (storeFields k) (seeReset s)) := by
  obtain ⟨a, h, run⟩ := reach
  obtain ⟨reg, cur, ld, st⟩ := prefixFacts good det code hk h.start h.dest h.src run
  have setup := prefixSetup good det code h hk run
  have p := physicalOfImageAt (s := seeReset s) hk cur.ready.atPC (h.image.transport reg.walk)
    setup.walk setup.ic setup.gcs setup.enc setup.zero
  refine ⟨authorityFor_cursor (E := E) cur p (fun hl => (ld hl).1), ?_⟩
  intro hs
  exact storeSite cur (by rcases hs with rfl|rfl <;> decide +kernel) (st hs).1 (st hs).2.1

local notation "I₀" => (IsaWitness.Forms.Export.instance
  (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))
open IsaWitness.Forms.Impl IsaWitness.Forms IsaWitness.Forms.Impl.Forms.LoadStore
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Walk.Site
open IsaWitness.Std.Mem.Store
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep

theorem storeOk {w : BitVec 32} {x : StpOffset.Fields}
    (enc : StpOffset.encode x = w) (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    {u s : State} (site : siteStpOffHalf w x u) (reach : ∃ f d, ReachExec u f s d w)
    (off : Debug.Off s) (user : Debug.UserCtx s) (a : CT0ScIsZero.AluExtra s) :
    ∃ t, (__DecodeExecute (real := Rat) .__A64 w : SailM Unit) s = .ok () t := by
  obtain ⟨bt, sp, lse, _, ready⟩ := site s reach
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    StpOffset.form StpOffset.data rfl
  rw [← enc]
  refine CT0ScIsZero.form_ok hv x off ?_ ?_
  · obtain ⟨_, see, impl, census⟩ := a
    exact ⟨user.el0, user.aarch64, user.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
      user.noAArch32Above, impl, user.securityEncoding, census⟩
  intro c hc
  obtain ⟨_, _, t, _, _, _, run, _⟩ := IsaWitness.Release.Export.KitStp.stpOff_case_run x _
    (IsaWitness.Release.Export.KitStp.stpOff_shape x sf ov Rat c hc) s bt sp lse
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (fun _ _ => True) (by
      intro st D e m
      obtain ⟨hw, al⟩ := ready st D e m
      rw [← e]
      obtain ⟨v, run, _⟩ := IsaWitness.Release.Export.KitStore.writePCallHalf_post hw rfl rfl al
        (IsaWitness.Release.Export.KitStp.stpData x.Rt x.Rt2 st.regs)
      exact ⟨v, run, trivial⟩)
  exact ⟨t, run⟩

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (WordCore)

theorem storeReached {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base) {r0 : Regs} {sec : Nat → Prop}
    {k : Nat} (hs : store k) {s u : State}
    (reach : reached (Entry E base retPC sec r0) k s)
    (exec : ∃ f d, ReachExec (seeReset s) f u d (words k))
    (core : WordCore (words k) u) (a : CT0ScIsZero.AluExtra u) :
    ∃ t, (__DecodeExecute (real := Rat) .__A64 (words k) : SailM Unit) u = .ok () t := by
  have hk : k < count := by rcases hs with rfl | rfl <;> decide
  refine storeOk ?_ ?_ ?_ ((authority good det code hk reach).2 hs) exec core.off core.user a
  all_goals rcases hs with rfl | rfl <;> decide +kernel

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmov
end
