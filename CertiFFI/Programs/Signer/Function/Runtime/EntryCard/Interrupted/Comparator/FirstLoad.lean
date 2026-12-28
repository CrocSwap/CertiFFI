/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComparatorStep
public import CertiFFI.Card.Rules.Release.Export.KitLoadVal
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.RetBT
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import CertiFFI.Card.Interrupt.InputFrame
public import CertiFFI.Card.Walk.Table

/-! The state after the comparator's first instruction, a load of two words, when no translation
asks for a table update. -/

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SvebM1b (gpr_of_endAgree gpr_of_projRegs kit_hend_of ldp_step pairRegs plannedRead_run see_gpr)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.FirstLoad
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator (Running)
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open IsaWitness.Std (State)
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open ArmFull
open IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

attribute [local instance] missingSysValid s3V2Top_Facts
attribute [local instance] modelFacts_ForArch modelFacts_Kit_Memory_Security
attribute [local instance] arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk
attribute [local instance] arch_ArchFacts_Fetch_FetchWord step_S3ExecSet
attribute [local instance] step_S3ExecChain step_S3MemHelpers
attribute [local instance] arch_S3Fetch modelFacts_Add_PairReads
attribute [local instance] arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
attribute [local instance] arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre
attribute [local instance] arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp
attribute [local instance] arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
attribute [local instance] arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl
attribute [local instance] s3V2Top_Leaves arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] modelFacts_Model_EndOfDecode arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] step_UserEndFrame modelFacts_Model_LocFrame_Restore
attribute [local instance] step_S3Undef arch_S3ProfileOff
attribute [local instance] arch_S3Interrupt step_S3SyncEnd
attribute [local instance] step_StepFacts arch_ArchFacts_Debug_Config
attribute [local instance] arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open
attribute [local instance] modelFacts_Model_Regime modelFacts_Model_SimdAccess
attribute [local instance] arch_ArchFacts_Open_Translate_IgpCongr

theorem of_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {out : List β},
    l.mapM f = some out → ∀ y ∈ out, ∃ x ∈ l, f x = some y
  | [], out, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; cases hy
  | a :: l, out, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, .head _, hb⟩
    · obtain ⟨x, hx, e⟩ := of_mapM hbs y hy
      exact ⟨x, .tail _ hx, e⟩

theorem planUpd_none (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (n : Nat)
    (plan : List (Nat × Option LeafUpdate)) (h : ∀ p ∈ plan, p.2 = none) :
    planUpd ee plan m n = m := by
  unfold planUpd
  have h' : ∀ p ∈ plan.take n, p.2 = none := fun p hp => h p (List.mem_of_mem_take hp)
  revert h'
  generalize plan.take n = l
  intro h'
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, h' a (.head _)]
    exact ih fun p hp => h' p (.tail _ hp)

/-- No translation in `s` asks for a table update. -/
def Still (s : State) : Prop := ∀ (v : BitVec 64) (c : Cfg) (p : Nat) (u : Option LeafUpdate)
  (a : Access), cfgAt s v = some c → okResult (translate c (memOf s) a v) = some (p, u) → u = none

variable {base a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {g : Rs} {s t : State}

/-- `t` is `s` after the load of `b0` and `b1` into X8 and X11, up to PC, BTYPE and hidden
registers. -/
structure Loaded (s t : State) (b0 b1 : BitVec 64) : Prop where
  mem : t.mem = s.mem
  gpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 8 b0).setIfInBounds 11 b1
  ps : ∀ f : PField, f ≠ .BTYPE → f ≠ .IT → f.get t.regs.PSTATE = f.get s.regs.PSTATE
  flags : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  fc : t.regs.FPCR = s.regs.FPCR
  fs : t.regs.FPSR = s.regs.FPSR
  rw : t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0
  ro : t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0
  elr : t.regs.bank_BitVec_64 .ELR_EL2 = s.regs.bank_BitVec_64 .ELR_EL2

theorem writeOther (a : BitVec 5) (v : BitVec 64) (r : Regs) :
    let q := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 a v r
    q.PSTATE = r.PSTATE ∧ q.SP_EL0 = r.SP_EL0 ∧ q._Z = r._Z ∧ q.FPCR = r.FPCR ∧ q.FPSR = r.FPSR ∧
      q.bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
      q.bank_BitVec_64 .TPIDRRO_EL0 = r.bank_BitVec_64 .TPIDRRO_EL0 := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem speOther (r : Regs) :
    let q := IsaWitness.Forms.Impl.LdstKit.speGPR r
    q.PSTATE = r.PSTATE ∧ q.SP_EL0 = r.SP_EL0 ∧ q._Z = r._Z ∧ q.FPCR = r.FPCR ∧ q.FPSR = r.FPSR ∧
      q.bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
      q.bank_BitVec_64 .TPIDRRO_EL0 = r.bank_BitVec_64 .TPIDRRO_EL0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pairOther (a b : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8))
    (r : Regs) : let q := pairRegs a b v r
    q.PSTATE = r.PSTATE ∧ q.SP_EL0 = r.SP_EL0 ∧ q._Z = r._Z ∧ q.FPCR = r.FPCR ∧ q.FPSR = r.FPSR ∧
      q.bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
      q.bank_BitVec_64 .TPIDRRO_EL0 = r.bank_BitVec_64 .TPIDRRO_EL0 := by
  have two : ∀ x y : BitVec 64, _ := fun x y =>
    (writeOther b y (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 a x r))
  have key : ∀ x y : BitVec 64,
      let q := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 b y
        (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 a x r)
      q.PSTATE = r.PSTATE ∧ q.SP_EL0 = r.SP_EL0 ∧ q._Z = r._Z ∧ q.FPCR = r.FPCR ∧
        q.FPSR = r.FPSR ∧ q.bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
        q.bank_BitVec_64 .TPIDRRO_EL0 = r.bank_BitVec_64 .TPIDRRO_EL0 := fun x y => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := two x y
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := writeOther a x r
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
      a7.trans b7⟩
  unfold pairRegs
  dsimp only
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key _ _
  split
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := speOther _
    exact ⟨c1.trans k1, c2.trans k2, c3.trans k3, c4.trans k4, c5.trans k5, c6.trans k6,
      c7.trans k7⟩
  · exact ⟨k1, k2, k3, k4, k5, k6, k7⟩

theorem pairBank (a b : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8))
    (r : Regs) : (pairRegs a b v r).bank_BitVec_64 = r.bank_BitVec_64 := by
  have one : ∀ (d : BitVec 5) (x : BitVec 64) (q : Regs),
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x q).bank_BitVec_64 =
        q.bank_BitVec_64 := by
    intro d x q
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
    split <;> rfl
  have spe : ∀ q : Regs, (IsaWitness.Forms.Impl.LdstKit.speGPR q).bank_BitVec_64 =
      q.bank_BitVec_64 := fun _ => rfl
  unfold pairRegs
  dsimp only
  split
  · rw [spe, one, one]
  · rw [one, one]

theorem firstLoad (line : Running base a0 a1 a2 a3 b0 b1 b2 b3 g 0 s)
    (still : Still (seeReset s)) (step : UserCycle Rat Words.invNoLs64 s t) :
    Loaded s t b0 b1 := by
  obtain ⟨-, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := line.1
  have hend := kit_hend_of (w := words 0) H hcs hWR hRS step.1
  obtain ⟨x, st, t1, v, hp, est, -, ⟨hreg, hps, helr, hbe, hmem, hlo, hhi⟩, hm, -, ha⟩ :=
    ldp_step I0 hI0 CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr CT0WF.primNoSee
      (CT0WF.canon_seeClean I0 hI0) (CT0WF.canon_drawsSafe I0 hI0 Rat) H step hel _ hf
      (by decide +kernel) ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun v st t => t.regs = st.regs ∧ st.regs.PSTATE = s.regs.PSTATE ∧
        st.regs.bank_BitVec_64 .ELR_EL2 = s.regs.bank_BitVec_64 .ELR_EL2 ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false ∧ t.mem = s.mem ∧ v.extractLsb' 0 64 = b0 ∧
        v.extractLsb' 64 64 = b1)
      (fun s0 hr => by
        obtain ⟨hb, hl, hbe, hbind, hc⟩ := hsite s0 hr
        refine ⟨hb, hl, fun st D e m => ?_⟩
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hc st D e m)
        obtain ⟨sF, drawn, reach⟩ := hr
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken CT0WF.cfgAtControlLocal
          CT0WF.s4_fetchInstr (reachFetchHyp H) reach
        obtain ⟨pa, u, tr, up⟩ := IsaWitness.Std.SveV1.reachUpdate (reachFetchHyp H) reach
        have here : cfgAt (seeReset s) (seeReset s).regs._PC = some c0 := by
          rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact hs.cfg
        have none := still _ _ _ _ _ here tr
        subst none
        have m0 : st.mem = (seeReset s).mem := m.trans up
        have cs : ∀ q, cfgAt st q = cfgAt (seeReset s) q := fun q =>
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { s0 with regs := (Register.SEE.set
              IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) } st q e).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 _ q)).trans (cfg q)
        obtain ⟨hlo, hhi⟩ := hbind st t v e m hpost
        obtain ⟨hreg, c, plan, got, -, hmem, -⟩ := hpost
        refine ⟨v, t, hrun, hreg, ?_, ?_, by rw [e]; exact hbe, ?_, hlo, hhi⟩
        · rw [e]; exact (IsaWitness.Release.Export.TwoRunReachExec.reachFrame (reachFetchHyp H) reach).pstate
        · have a := (IsaWitness.Release.Export.TwoRunReachExec.reachFrame (reachFetchHyp H) reach).agree
            (ls := [.bBitVec_64 .ELR_EL2]) (by decide +kernel) _ (.head _)
          have b := congrArg (fun r : Regs => r.bank_BitVec_64 .ELR_EL2) a
          simp only [Loc.copy, Sail.ConcurrencyInterfaceV1.RegMap.set, ite_true] at b
          rw [e]; exact b.symm
        rw [hmem, planUpd_none _ _ _ _ fun p hp => ?_, m0]
        · rfl
        obtain ⟨i, -, at_⟩ := of_mapM got p hp
        unfold readAt? at at_
        rw [cs] at at_
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at at_
        obtain ⟨d, hd, ok⟩ := at_
        have mo : memOf st = memOf (seeReset s) := by unfold memOf; rw [m0]
        rw [mo] at ok
        exact still _ _ p.1 p.2 _ hd ok)
      (fun v st t h => by rw [h.1]; exact ⟨rfl, rfl, rfl⟩) InstrFrame.endFp hend
  replace ha : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
      Agree [l] (pairRegs 8#5 11#5 v t1.regs) t.regs := ha
  have gp : (pairRegs 8#5 11#5 v t1.regs).gpr = (s.regs.gpr.setIfInBounds 8 b0).setIfInBounds 11 b1 := by
    rw [IsaWitness.Release.Export.SvebM1b.P.pairRegs_gpr _ _ _ _ (hreg ▸ hbe) (by decide) (by decide), hreg, est, see_gpr,
      gpr_of_projRegs hp, hlo, hhi]
    rfl
  have one : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
      l.copy (pairRegs 8#5 11#5 v t1.regs) t.regs = t.regs := fun l hl => ha l hl l (.head _)
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := pairOther 8#5 11#5 v t1.regs
  replace o1 := o1.trans (congrArg Regs.PSTATE hreg)
  replace o2 := o2.trans (congrArg Regs.SP_EL0 hreg)
  replace o3 := o3.trans (congrArg Regs._Z hreg)
  replace o4 := o4.trans (congrArg Regs.FPCR hreg)
  replace o5 := o5.trans (congrArg Regs.FPSR hreg)
  replace o6 := o6.trans (congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDR_EL0) hreg)
  replace o7 := o7.trans (congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDRRO_EL0) hreg)
  have same {α : Type} (f : UserRegs → α) : f (projRegs x) = f (projRegs s) := congrArg f hp
  refine ⟨hm.trans hmem, (gpr_of_endAgree ha).trans gp, fun f hb hi => ?_, ?_, ?_, fun i => ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · have a := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate (ha (.pstate f)
      (by cases f <;> first | exact absurd rfl hb | exact absurd rfl hi | decide +kernel)) f (.head _)
    rw [← a, o1, hps]
  · have a := one .nzcv (by decide +kernel)
    have f {α : Type} (p : ProcState → α)
        (h : p (Loc.nzcv.copy (pairRegs 8#5 11#5 v t1.regs) t.regs).PSTATE =
          p (pairRegs 8#5 11#5 v t1.regs).PSTATE) : p t.regs.PSTATE = p s.regs.PSTATE :=
      (congrArg (fun r : Regs => p r.PSTATE) a).symm.trans (h.trans (congrArg p (o1.trans hps)))
    exact ⟨f ProcState.N rfl, f ProcState.Z rfl, f ProcState.C rfl, f ProcState.V rfl⟩
  · have a := congrArg (fun r : Regs => r.SP_EL0) (one (.field .SP_EL0) (by decide +kernel))
    exact a.symm.trans (o2.trans ((congrArg Regs.SP_EL0 est).trans (same UserRegs.sp)))
  · have a := congrArg (fun r : Regs => r._Z[i]) (one (.z i) (by revert i; decide +kernel))
    have b : (pairRegs 8#5 11#5 v t1.regs)._Z[i] = t.regs._Z[i] := by simpa [Loc.copy] using a
    rw [← b, o3, est]
    exact same fun u => u.vlow i
  · have a := congrArg (fun r : Regs => r.FPCR) (one (.field .FPCR) (by decide +kernel))
    exact a.symm.trans (o4.trans ((congrArg Regs.FPCR est).trans (same UserRegs.fpControl)))
  · have a := congrArg (fun r : Regs => r.FPSR) (one (.field .FPSR) (by decide +kernel))
    exact a.symm.trans (o5.trans ((congrArg Regs.FPSR est).trans (same UserRegs.fpStatus)))
  · have a := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDR_EL0)
      (one (.bBitVec_64 .TPIDR_EL0) (by decide +kernel))
    have b : (pairRegs 8#5 11#5 v t1.regs).bank_BitVec_64 .TPIDR_EL0 =
      t.regs.bank_BitVec_64 .TPIDR_EL0 := by simpa [Loc.copy] using a
    rw [← b, o6, est]
    exact same UserRegs.tlsRW
  · have a := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDRRO_EL0)
      (one (.bBitVec_64 .TPIDRRO_EL0) (by decide +kernel))
    have b : (pairRegs 8#5 11#5 v t1.regs).bank_BitVec_64 .TPIDRRO_EL0 =
      t.regs.bank_BitVec_64 .TPIDRRO_EL0 := by simpa [Loc.copy] using a
    rw [← b, o7, est]
    exact same UserRegs.tlsRO
  · have a := congrArg (fun r : Regs => r.bank_BitVec_64 .ELR_EL2)
      (one (.bBitVec_64 .ELR_EL2) (by decide +kernel))
    have b : (pairRegs 8#5 11#5 v t1.regs).bank_BitVec_64 .ELR_EL2 =
      t.regs.bank_BitVec_64 .ELR_EL2 := by simpa [Loc.copy] using a
    rw [← b, pairBank, hreg]
    exact helr

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.FirstLoad
end
