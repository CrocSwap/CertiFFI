/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RecordedMemory
open IsaWitness.Release.Export.KitLdpPost (baseVal_congr baseVal_see)
open IsaWitness.Release.Export.KitTwoRunStep (bumps_run_exact)
open IsaWitness.Release.Export.SvebM1b (case_transfer hfw_of_fetch kit_hend_of plannedRead_run site_bti)
open IsaWitness.Release.TwoRun.ScalarIndex (Op Shape addr base n seen start tc word)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp run_setRegs run_test site_mem site_view)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0AccessFrame
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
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
open Forms.LoadStore
open CertiFFI.Card.Walk.Site

open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Std.Mem.Store
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs


open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts
open IsaWitness.Cycle.Proof.User
open IsaWitness.Forms.Impl.LdstKit (pbytes2)
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts

open CertiFFI.Card.Rules.Release.TwoRun ScalarIndex KitTwoRunStep

private theorem oneLoc {a b : Regs} {l : Loc} (hl : l ∈ g4Locs)
    (h : Agree g4Locs a b) : Agree [l] a b := by
  intro z hz
  rw [List.mem_singleton.mp hz]
  exact h l hl

theorem caseAgree {s t : State} {pc : BitVec 64} {x : Op} {body : Prog}
    (r : Ready s pc (word x)) (cf : classifyForm (word x) = some x.form)
    (full : IsaWitness.Forms.Export.Inventory.fullData x.form = some x.data)
    (shape : Shape x body)
    (run : ∀ u, (∃ f d, ReachExec (seeReset s) f u d (word x)) →
      btiFault (seen x u) = false ∧
      ∃ v, body.run (seen x u) = .ok () v ∧ Agree g4Locs (seen x u).regs v.regs)
    (cyc : UserCycle Rat fullInventory s t) :
    Agree g4Locs (seeReset s).regs t.regs := by
  obtain ⟨_,_,_,B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hend := kit_hend_of (w := word x) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  have hc : InstrCycle Rat fullInventory (seeReset s) t := cyc
  obtain ⟨_,hout,hnexc,_⟩ := hc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w sFetch sX sExec sMid d cs hform hfetch hexec hmid _ _ =>
    have hw : w = word x := hf w sFetch hfetch
    subst w
    have endFrame := hend sX sExec sMid d cs hform hexec
    obtain ⟨bt,v,hv,ag⟩ := run sX hexec
    have ok (p : Prog) (hp : ∃ b, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix x.form.seeIndex x.ks
        (IsaWitness.Forms.Impl.EodCases.eodW b body)) : p.run sX = .ok () v := by
      obtain ⟨b,rfl⟩ := hp
      unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
      rw [run_setRegs,bumps_run_exact]
      cases b
      · exact hv
      change (Prog.test btiFault _ _).run (seen x sX) = _
      rw [run_test,bt]
      exact hv
    have applyCase := case_transfer I₀ rfl (real := Rat) H.invCanon x.form x.data full
      (word x) cf x.fields rfl (fun p => p.run sX = .ok () v) (fun c hc => ok _ (shape c hc))
    obtain ⟨hcs,_,harm⟩ := hform
    rcases harm with ⟨hd,rfl⟩ | ⟨d0,c0,_,hd0,hc0,_,herr,_⟩
    · have hok := applyCase d hd cs hcs
      have eq : v = sMid := by
        rcases hmid with hm|⟨hm,_⟩ <;> rw [hok] at hm <;> cases hm
        rfl
      subst sMid
      obtain ⟨_,_,hre⟩ := hexec
      have first : Agree g4Locs (seeReset s).regs sExec.regs :=
        InstrFrame.reachExec_agree g4Locs_reach IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp H) hre
      intro l hl
      have see : Agree [l] sExec.regs (seen x sExec).regs := by
        unfold seen
        rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
        exact agree_of_restore (IsaWitness.Forms.Impl.BtiStep.see_frames _ _) ((by decide +kernel :
          ∀ z ∈ g4Locs, ∀ y ∈ IsaWitness.Forms.Impl.BtiStep.seeFootprint, y.overlaps z = false) l hl)
      exact agree_trans (oneLoc hl first) (agree_trans see (agree_trans (oneLoc hl ag)
        (endFrame hok l (g4Locs_end l hl)))) l (List.mem_singleton_self l)
    rw [applyCase d0 hd0 c0 hc0] at herr
    cases herr

private theorem sample {l : Loc} (hl : l ∈ g4Locs) (r : Regs) :
    Agree [l] r (IsaWitness.Release.Export.KitStore.storeRegs r) := by
  unfold IsaWitness.Release.Export.KitStore.storeRegs
  split
  · exact agree_of_restore (IsaWitness.Forms.Impl.LdstKit.spe_frames _) ((by decide +kernel :
      ∀ z ∈ g4Locs, ∀ y ∈ IsaWitness.Forms.Impl.LdstKit.speFp, y.overlaps z = false) l hl)
  exact IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _

private theorem put {l : Loc} (hl : l ∈ g4Locs) (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    Agree [l] r (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r) :=
  IsaWitness.Release.Export.SvebM1b.agree_writeX64 ((by decide +kernel :
    ∀ z ∈ g4Locs, ∀ i, (Loc.gpr i).overlaps z = false) l hl) d v r

private theorem wb {l : Loc} (hl : l ∈ g4Locs) (d : BitVec 5) (no : d.toNat ≠ 31)
    (a : BitVec 64) (r : Regs) : Agree [l] r (IsaWitness.Release.Export.KitStorePost.baseRegs d a r) := by
  unfold IsaWitness.Release.Export.KitStorePost.baseRegs
  simp only [no,ite_false]
  exact agree_trans (put hl d a r) (sample hl _)

variable {s t : State} {pc : BitVec 64} {x : Op}
def delta (x : Op) : BitVec 64 := if x.post then 0 else x.offset

private theorem tag (no : x.post = true → x.rn.toNat ≠ 31) : tc x = (x.rn.toNat != 31) := by
  cases h : x.post
  · simp [tc,h]
  simp [tc,h,no h]

private theorem atBase (x : Op) (s : State) :
    addr x s = baseVal x.rn s.regs + delta x := by
  unfold addr base seen delta
  rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs,baseVal_see]
  cases x.post <;> simp

private theorem startRegs (x : Op) (s : State) :
    (start x s).regs = Register.SEE.set x.form.seeIndex s.regs :=
  (IsaWitness.Release.Export.KitScalarExact.regs _ _ _ _).trans (IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _)

private theorem startMem (x : Op) (s : State) : (start x s).mem = s.mem := by
  simp only [start,IsaWitness.Release.Export.KitScalarExact.start,IsaWitness.Release.Export.KitScalarExact.front,seen,IsaWitness.Release.Export.KitTwoRunStep.skipState_mem]

theorem loadAgree (r : Ready s pc (word x)) (cf : classifyForm (word x) = some x.form)
    (full : IsaWitness.Forms.Export.Inventory.fullData x.form = some x.data)
    (shape : Shape x (IsaWitness.Release.TwoRun.ScalarIndex.Read.prog x)) (no : x.post = true → x.rn.toNat ≠ 31)
    (site : LineCert.siteLoadUB (word x) x.form.seeIndex x.dsz x.rn (delta x) (seeReset s))
    (cyc : UserCycle Rat fullInventory s t) :
    Agree g4Locs (seeReset s).regs t.regs := by
  refine caseAgree r cf full shape ?_ cyc
  intro u hu
  obtain ⟨bt,sp,ready⟩ := site u hu
  have e : (seen x u).regs = Register.SEE.set x.form.seeIndex u.regs := IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _
  have hs : x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x u).regs = false :=
    by rw [e]; exact sp
  obtain ⟨D,draw,_⟩ := IsaWitness.Release.Export.KitScalarExact.pairedAt x.l1 x.l2 (s := seen x u) (t := seen x u) rfl rfl
  obtain ⟨v,y,run,post⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run (ready _ D (startRegs x u) (startMem x u))
  have rd : (IsaWitness.Std.Mem.Call.read (addr x u) (n x) (IsaWitness.Release.TwoRun.ScalarIndex.Read.desc x u D)).run (start x u) =
      .ok v y := by
    rw [atBase,IsaWitness.Release.TwoRun.ScalarIndex.Read.desc,e,tag no]
    exact run
  refine ⟨by unfold btiFault; rw [e]; exact bt,IsaWitness.Release.TwoRun.ScalarIndex.Read.finish x u v y,?_,?_⟩
  · cases hp : x.post <;> simp only [IsaWitness.Release.TwoRun.ScalarIndex.Read.prog,IsaWitness.Release.TwoRun.ScalarIndex.Read.finish,IsaWitness.Release.TwoRun.ScalarIndex.Read.val,IsaWitness.Release.TwoRun.ScalarIndex.Read.desc,tc,addr,hp,
      Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_false,ite_true] at rd ⊢
    · exact IsaWitness.Release.Export.KitScalarExact.loadOffset x.l1 x.l2 x.dsz x.regsz false x.rn x.rt x.offset _ hs D draw v y rd
    exact IsaWitness.Release.Export.KitScalarExact.loadPost x.l1 x.l2 x.dsz x.regsz false x.rn x.rt x.offset _ hs D draw v y rd
  intro l hl
  have ey : y.regs = (seen x u).regs := post.1.trans (IsaWitness.Release.Export.KitScalarExact.regs _ _ _ _)
  dsimp only [IsaWitness.Release.TwoRun.ScalarIndex.Read.finish]
  rw [ey]
  have h := put hl x.rt (IsaWitness.Release.TwoRun.ScalarIndex.Read.val x v) (seen x u).regs
  split
  · rename_i hp
    exact agree_trans h (wb hl x.rn (no hp) _ _) l (List.mem_singleton_self l)
  exact agree_trans h (sample hl _) l (List.mem_singleton_self l)

theorem storeAgree (r : Ready s pc (word x)) (cf : classifyForm (word x) = some x.form)
    (full : IsaWitness.Forms.Export.Inventory.fullData x.form = some x.data)
    (shape : Shape x (IsaWitness.Release.TwoRun.ScalarIndex.Write.prog x)) (no : x.post = true → x.rn.toNat ≠ 31)
    (site : LineCert.siteStoreUB (word x) x.form.seeIndex x.dsz x.rn (delta x) (seeReset s))
    (cyc : UserCycle Rat fullInventory s t) :
    Agree g4Locs (seeReset s).regs t.regs := by
  refine caseAgree r cf full shape ?_ cyc
  intro u hu
  obtain ⟨bt,sp,ready⟩ := site u hu
  have e : (seen x u).regs = Register.SEE.set x.form.seeIndex u.regs := IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _
  have hs : x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x u).regs = false :=
    by rw [e]; exact sp
  obtain ⟨D,draw,_⟩ := IsaWitness.Release.Export.KitScalarExact.pairedAt x.l1 x.l2 (s := seen x u) (t := seen x u) rfl rfl
  obtain ⟨hw,al⟩ := ready _ D (startRegs x u) (startMem x u)
  obtain ⟨y,run,post⟩ := IsaWitness.Release.Export.KitStore.writeCall_post hw rfl rfl al (IsaWitness.Release.TwoRun.ScalarIndex.Write.payload x u)
  have wr : (IsaWitness.Std.Mem.Call.write (addr x u) (n x) (IsaWitness.Release.TwoRun.ScalarIndex.Write.desc x u D)
      (IsaWitness.Release.TwoRun.ScalarIndex.Write.payload x u)).run (start x u) = .ok () y := by
    rw [atBase,IsaWitness.Release.TwoRun.ScalarIndex.Write.desc,e,tag no]
    rw [startRegs,IsaWitness.Release.Export.KitStore.storeVAB,baseVal_see] at run
    exact run
  refine ⟨by unfold btiFault; rw [e]; exact bt,IsaWitness.Release.TwoRun.ScalarIndex.Write.finish x u y,?_,?_⟩
  · cases hp : x.post <;> simp only [IsaWitness.Release.TwoRun.ScalarIndex.Write.prog,IsaWitness.Release.TwoRun.ScalarIndex.Write.finish,IsaWitness.Release.TwoRun.ScalarIndex.Write.desc,tc,addr,hp,
      Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_false,ite_true] at wr ⊢
    · exact IsaWitness.Release.Export.KitScalarExact.storeOffset x.l1 x.l2 x.dsz x.rn x.rt x.offset _ hs D draw y wr
    exact IsaWitness.Release.Export.KitScalarExact.storePost x.l1 x.l2 x.dsz x.rn x.rt x.offset _ hs D draw y wr
  intro l hl
  have ey : y.regs = (seen x u).regs := post.1.trans (IsaWitness.Release.Export.KitScalarExact.regs _ _ _ _)
  dsimp only [IsaWitness.Release.TwoRun.ScalarIndex.Write.finish]
  rw [ey]
  split
  · rename_i hp
    exact wb hl x.rn (no hp) _ _ l (List.mem_singleton_self l)
  exact sample hl _ l (List.mem_singleton_self l)

open CertiFFI.Card.Entry CertiFFI.Card.Walk.Region
open WriteReadyViewAF CT0Decode
local notation "hCL" => IsaWitness.Export.C2.cfgAtControlLocal
local notation "hS4" => IsaWitness.Export.S4.s4_fetchInstr

theorem storePairAgree {E : Env} {P : VA → Prop} {p : RunStep} {op : Listing.Op}
    {rt2 : BitVec 5} (x : IsaWitness.Release.TwoRun.ScalarIndex.Op)
    (h : Retired E P p op (IsaWitness.Release.TwoRun.PairIndex.len x / 2))
    (sh : CertiFFI.Card.Entry.shape op = .memory (accessAt x (IsaWitness.Release.TwoRun.PairIndex.len x) true))
    (eq : op.encode = word x)
    (full : IsaWitness.Forms.Export.Inventory.fullData x.form = some x.data)
    (shape : IsaWitness.Release.TwoRun.ScalarIndex.Shape x (IsaWitness.Release.TwoRun.PairIndex.prog x rt2))
    (no : x.post = true → x.rn.toNat ≠ 31)
    (size : IsaWitness.Release.TwoRun.PairIndex.len x = 8 ∨ IsaWitness.Release.TwoRun.PairIndex.len x = 16)
    (cf : classifyForm op.encode = some x.form)
    (cyc : UserCycle Rat fullInventory p.pre p.post) :
    Agree g4Locs (seeReset p.pre).regs p.post.regs := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  let d := accessAt x (IsaWitness.Release.TwoRun.PairIndex.len x) true
  have a : d.Valid E P p (IsaWitness.Release.TwoRun.PairIndex.len x / 2) := by
    have acc := h.access
    rw [sh] at acc
    exact acc
  have perm : OpStep.WriteNormalOK E p.pre (d.addr p.pre) (IsaWitness.Release.TwoRun.PairIndex.len x) := a.permission
  have r := h.cursor.ready
  rw [eq] at r cf
  obtain ⟨_,_,_,B⟩ := r.start
  refine caseAgree r cf full shape ?_ cyc
  rintro u ⟨f,z,reach⟩
  have hsp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp B.H) reach).2.2.2.1
  obtain ⟨_,_,_,_,lse⟩ := site_mem x.form.seeIndex B.H reach
  have e : (seen x u).regs = Register.SEE.set x.form.seeIndex u.regs := IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _
  have hs : x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x u).regs = false := by
    intro h31
    unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [e,show (Register.SEE.set x.form.seeIndex u.regs).SP_EL0 = u.regs.SP_EL0 from rfl,
      hsp,show (seeReset p.pre).regs.SP_EL0 = p.pre.regs.SP_EL0 from rfl,a.stack h31,Bool.and_false]
  obtain ⟨D,draw,_⟩ := IsaWitness.Release.Export.KitStpExact.paired (s := seen x u) (t := seen x u) rfl rfl
  obtain ⟨v,reg,out⟩ := IsaWitness.Release.Export.KitStpExact.pair_run x.dsz x.post x.rn x.rt rt2 x.offset x.post (tc x)
    (seen x u) hs (by rw [e]; exact lse) D draw (fun st t => t.regs = st.regs) (by
      intro st hr hm _
      have mem : st.mem = u.mem := hm.trans (IsaWitness.Release.Export.KitTwoRunStep.skipState_mem _ _)
      obtain ⟨_,_,hg⟩ := site_view hCL hS4 B.H reach h.cursor.sep (hr.trans e) mem
      have sp : st.regs.SP_EL0 = (seeReset p.pre).regs.SP_EL0 := by rw [hr,e]; exact hsp
      have va : addr x u = d.addr p.pre := by
        rw [atBase,show baseVal x.rn u.regs = baseVal x.rn st.regs by rw [hr,e,baseVal_see],
          baseVal_congr x.rn hg sp]
        rfl
      have hw := store_writeReady_normal_af hCL hS4 B.H reach (hr.trans e) mem perm.access.wr
        (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 B.H reach (hr.trans e) mem (perm.normal i hi))
        (.inr (.inr (.inr size))) (pair := true) (fun _ => size) a.span.low (tc x) D
      rw [hr,← va] at hw
      have al : isAligned (addr x u) (IsaWitness.Release.TwoRun.PairIndex.len x / 2) = true := by
        rw [va]
        simp [isAligned,a.span.aligned]
      obtain ⟨v,run,post⟩ := IsaWitness.Release.Export.KitStore.writePCallHalf_post hw rfl rfl al (IsaWitness.Release.TwoRun.PairIndex.payload x rt2 u)
      exact ⟨v,run,post.1⟩)
  refine ⟨by unfold btiFault; rw [e]; exact site_bti hS4 _ B.H reach h.cursor.bt,_,out,?_⟩
  have ev : v.regs = (seen x u).regs := reg.trans (IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _)
  intro l hl
  dsimp only
  rw [ev]
  cases hp : x.post
  · exact sample hl _ l (List.mem_singleton_self l)
  exact wb hl x.rn (no hp) _ _ l (List.mem_singleton_self l)

open IsaWitness.Forms.Impl.Forms.LoadStore

/-- Use the same case lemma for the narrow paired load. -/
def narrowOp (x : LdpOffset.Fields) : IsaWitness.Release.TwoRun.ScalarIndex.Op :=
  ⟨LdpOffset.form,LdpOffset.data,x,[],32,x.Rn,x.Rt,LdpOffset.offset x,false,64,4456,4457⟩

theorem narrowAgree {E : Env} {P : VA → Prop} {p : RunStep} {x : LdpOffset.Fields}
    (h : Retired E P p (.ldp x) 8) (sf : x.sf = 0#1) (ov : LdpOffset.ovLDP x = false)
    (cf : classifyForm (LdpOffset.encode x) = some LdpOffset.form)
    (cyc : UserCycle Rat fullInventory p.pre p.post) :
    Agree g4Locs (seeReset p.pre).regs p.post.regs := by
  let d : CertiFFI.Card.Entry.Access := ⟨x.Rn,LdpOffset.offset x,8,false,none⟩
  have a : d.Valid E P p 8 := by
    have acc := h.access
    have sz : 2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LdpOffset.dsz x) = 8 := by
      simp only [LdpOffset.dsz,sf]
      decide +kernel
    simp only [CertiFFI.Card.Entry.shape,sz] at acc
    exact acc
  have perm : Access.Read p (d.addr p.pre) 8 := a.permission
  obtain ⟨_,_,_,B⟩ := h.cursor.ready.start
  refine caseAgree (x := narrowOp x) h.cursor.ready cf rfl (IsaWitness.Release.TwoRun.LdpExact.narrow x sf ov).shape ?_ cyc
  rintro u ⟨f,z,reach⟩
  let w := seen (narrowOp x) u
  have e : w.regs = Register.SEE.set LdpOffset.form.seeIndex u.regs := rfl
  have hsp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp B.H) reach).2.2.2.1
  obtain ⟨_,_,_,_,lse⟩ := site_mem LdpOffset.form.seeIndex B.H reach
  have hs : x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad w.regs = false := by
    intro h31
    unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [e,show (Register.SEE.set LdpOffset.form.seeIndex u.regs).SP_EL0 = u.regs.SP_EL0 from rfl,
      hsp,show (seeReset p.pre).regs.SP_EL0 = p.pre.regs.SP_EL0 from rfl,a.stack h31,Bool.and_false]
  obtain ⟨D,draw,_⟩ := IsaWitness.Release.Export.KitStpExact.paired (s := w) (t := w) rfl rfl
  let st := IsaWitness.Release.Export.KitLdpExact.enter x.Rn w
  have er : st.regs = w.regs := by
    unfold st
    rw [IsaWitness.Release.Export.KitLdpExact.enter_eq,IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
  have mem : st.mem = u.mem := by
    unfold st
    rw [IsaWitness.Release.Export.KitLdpExact.enter_eq,IsaWitness.Release.Export.KitTwoRunStep.skipState_mem]
    rfl
  obtain ⟨_,_,hg⟩ := site_view hCL hS4 B.H reach h.cursor.sep (er.trans e) mem
  have sp : st.regs.SP_EL0 = (seeReset p.pre).regs.SP_EL0 := by rw [er,e]; exact hsp
  have va : IsaWitness.Release.Export.KitLdpExact.address false x.Rn (LdpOffset.offset x) w = d.addr p.pre := by
    change baseVal x.Rn w.regs + LdpOffset.offset x = _
    rw [← er,baseVal_congr x.Rn hg sp]
    rfl
  have hw := IsaWitness.Release.Export.Walk.Pair32.ldpW_readReady hCL hS4 B.H reach h.cursor.sep (er.trans e) mem perm.readable
    (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 B.H reach (er.trans e) mem (perm.normal i hi))
    a.span.low (LdpOffset.tc x) D
  rw [← va,← e] at hw
  obtain ⟨v,t,run,post⟩ := plannedRead_run hw
  have out := IsaWitness.Release.Export.KitLdpExact.run 32 x.Rn x.Rt x.Rt2 (LdpOffset.offset x) false (LdpOffset.tc x)
    w hs lse D draw v t run
  refine ⟨site_bti hS4 _ B.H reach h.cursor.bt,_,out,?_⟩
  have eq : t.regs = w.regs := post.1.trans er
  intro l hl
  dsimp only
  rw [eq]
  exact agree_trans (put hl x.Rt _ _) (agree_trans (put hl x.Rt2 _ _) (sample hl _))
    l (List.mem_singleton_self l)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0AccessFrame
end
