/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.AfterMove
public import CertiFFI.Card.Interrupt.Entry.Interrupted.ReturnList
public import CertiFFI.Card.Walk.Table

/-! The memory facts of the state after `mov x0, x1`. -/

open IsaWitness.Release.Export.KitL1 (flagWrite_hW flagWrite_kept gprVec hWg_of_gpr logical_cases logical_hWf_keep logical_hWgA onGpr userNZCV)
open IsaWitness.Release.Export.S3RebuildCfg (pstate_IL_of_agree)
open IsaWitness.Release.Export.SvebM1b (ExtraKept formAvoidsOkPL_append_left kit_hend_of site_bti)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted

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
set_option maxHeartbeats 300000
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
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
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)

open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Chip
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)

open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join (kernel record)
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open IsaWitness.Std.Regime IsaWitness.Release.Export.Assumptions

section Status
open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Release.Export
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv KitL1
/-- The register form of `mov` keeps the floating-point status. -/
theorem movStatus {s t : State} {pc : BitVec 64} (r : Ready s pc movWord) (g : RegGuard s movWord)
    (cyc : UserCycle Rat fullInventory s t) : t.regs.FPSR = s.regs.FPSR := by
  have site : LineCert.siteReg movWord (seeReset s) := by
    obtain ⟨c, a, q, B⟩ := r.start
    rintro idx m ⟨sF, draw, hr⟩ y hy
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr idx B.H hr g.bt
    unfold btiFault at h ⊢
    rw [hy]; exact h
  have rd := CertiFFI.Card.Walk.Ready.line r (site := LineCert.siteReg movWord) site
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := rd
  have hend := kit_hend_of (w := movWord) H hcs hWR hRS cyc.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    IsaWitness.Release.Export.KitL1.regForm_nzcv (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
      (V := IsaWitness.Release.Export.FormInventory.quiet)) rfl
        IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat) H cyc hel _ hf
      _ Orr.data rfl (by decide +kernel) _ _ _
      (writeResult .LogicalOp_ORR false false (Orr.operands movX))
      (footprint false (Orr.operands movX)) movX (by decide +kernel)
      (logical_cases .LogicalOp_ORR false false Orr.operands movX _ _ (by decide +kernel) Rat)
      (fun s0 h s' hs' => hsite _ s0 h s' hs')
      (fun r => flagWrite_hW _ _ _ _ r) (Orr.operands movX).Rd.toNat
      (fun u => (result .LogicalOp_ORR false (Orr.operands movX) (onGpr (gprVec u))).1)
      (hWg_of_gpr _ _ (fun g => (result .LogicalOp_ORR false (Orr.operands movX) (onGpr g)).1)
        (logical_hWgA .LogicalOp_ORR false false (Orr.operands movX)))
      userNZCV (logical_hWf_keep .LogicalOp_ORR false (Orr.operands movX))
      (fun r => flagWrite_kept _ _ _ _ r) hend
  exact h
end Status

/-- What a program sees after the mov, apart from PC and X0, is as in the start state. -/
structure Mild (t : State) : Prop where
  sp : t.regs.SP_EL0 = sB.regs.SP_EL0
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (sB.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept sB.regs t.regs
  fpsr : t.regs.FPSR = sB.regs.FPSR
  flags : t.regs.PSTATE.N = sB.regs.PSTATE.N ∧ t.regs.PSTATE.Z = sB.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = sB.regs.PSTATE.C ∧ t.regs.PSTATE.V = sB.regs.PSTATE.V

theorem bits4 (n z c v : BitVec 1) :
    Sail.BitVec.extractLsb (n ++ z ++ c ++ v) 3 3 = n ∧
      Sail.BitVec.extractLsb (n ++ z ++ c ++ v) 2 2 = z ∧
    Sail.BitVec.extractLsb (n ++ z ++ c ++ v) 1 1 = c ∧
      Sail.BitVec.extractLsb (n ++ z ++ c ++ v) 0 0 = v := by
  revert n z c v; decide

theorem mild (t : State) (ht : SailCycleV42 Rat sB t) : Mild t := by
  obtain ⟨s1, cyc, next, post⟩ := movCycle (tid :=
    0) startAt sB_ret startFacts (fun j hj => covers j (by omega))
  have e : s1 = t := by
    unfold SailCycleV42 at cyc ht
    rw [cyc] at ht
    cases ht; rfl
  subst e
  have f := post.out.2.2.1
  have el : (sB.regs.PSTATE.EL == 0#2) = true := by rw [startAt.el0.1]; rfl
  have b := bits4 sB.regs.PSTATE.N sB.regs.PSTATE.Z sB.regs.PSTATE.C sB.regs.PSTATE.V
  simp only [IsaWitness.Release.Export.KitL1.userNZCV, projRegs, el, ite_true] at f
  exact ⟨post.out.2.2.2.1, post.vec, post.extra, movStatus startAt.ready ⟨startAt.small, movNR,
    formAvoidsOkPL_append_left movContinues.av, startAt.bt, startAt.sep⟩ post.cycle,
    f.1.trans b.1, f.2.1.trans b.2.1, f.2.2.1.trans b.2.2.1, f.2.2.2.trans b.2.2.2⟩

/-- The registers the return is evaluated from: the start registers with the PC and the general
registers of `t`. -/
def evalRegs (t : State) : Regs := { sB.regs with _PC := t.regs._PC, gpr := t.regs.gpr }

theorem back {ls : List Loc} {a b : Regs} (h : Agree ls a b) : Agree ls b a := fun l hl =>
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm (l := l)
    (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact h x hl) l (.head _)

/-- Writing a register its own value changes nothing. -/
theorem setSelf {K V : Type} [DecidableEq K] (m : Sail.ConcurrencyInterfaceV1.RegMap K V) (k : K) :
    m.set k (m k) = m := by
  funext j
  by_cases e : j = k
  · subst e; simp [Sail.ConcurrencyInterfaceV1.RegMap.set]
  · simp [Sail.ConcurrencyInterfaceV1.RegMap.set, e]
/-- No setting is a general register. -/
def plain : Loc → Bool
  | .gpr _ | .z _ | .vlow _ | .p _ => false
  | _ => true
theorem gprFree (r : Regs) (g : Vector (BitVec 64) 31) :
    Agree AfterReturn.kept r { r with gpr := g } := by
  have all : ∀ l ∈ AfterReturn.kept, plain l = true := by decide +kernel
  intro l hl
  have p := all l hl
  clear all hl
  cases l <;> first
    | (exact Bool.noConfusion p)
    | (rename_i f; cases f <;> rfl)
    | (simp only [Loc.copy]; rw [IsaWitness.Release.Export.Interrupt.Entry.Interrupted.AfterReturn.setBack])
    | (simp only [Loc.copy, setSelf])
    | rfl

theorem baseMov (t : State) (ht : SailCycleV42 Rat sB t) : AfterReturn.Base t (evalRegs t) := by
  have a := afterMov.2 t ht
  have m := mild t ht
  have el := startAt.el0.1
  have el' := a.at1.el0.1
  have tpl := a.at1.profile.replay.1
  have dis : ∀ l ∈ AfterReturn.kept, (Loc.bInt .SEE).overlaps l = false := by decide +kernel
  have seeT : Agree AfterReturn.kept t.regs (seeReset t).regs := IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset dis t
  have pcg : Agree AfterReturn.kept sB.regs (evalRegs t) := by
    have p : Agree AfterReturn.kept sB.regs { sB.regs with _PC := t.regs._PC } :=
      AfterReturn.one (l := .field ._PC) (g := fun r => { r with _PC := t.regs._PC })
        (by intro r; rfl) (by decide +kernel) _
    exact IsaWitness.Release.Export.CycleKeepsUser.agree_comp p (gprFree _ _)
  have kt : Agree AfterReturn.kept sB.regs (seeReset t).regs := by
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · obtain ⟨s1, cyc, next, post⟩ := movCycle (tid :=
      0) startAt sB_ret startFacts (fun j hj => covers j (by omega))
      have e : s1 = t := by
        unfold SailCycleV42 at cyc ht
        rw [cyc] at ht
        cases ht; rfl
      subst e
      obtain ⟨c, a, f, B⟩ := startAt.ready.start
      have ag := IsaWitness.Release.Export.S3Rebuild.next_agree B (formAvoidsOkPL_append_left movContinues.av) post.cycle
      rw [sB_reset] at ag
      exact ag l h
    · exact back tpl.fields l h
  refine ⟨IsaWitness.Release.Export.CycleKeepsUser.agree_comp seeT (IsaWitness.Release.Export.CycleKeepsUser.agree_comp (back kt) pcg), ?_,
    tpl.debug.symm, el, startAt.el0.2.2.2⟩
  · obtain ⟨x1, x2, x3, x4, x5⟩ := m.extra
    obtain ⟨n, z, c, v⟩ := m.flags
    have il : t.regs.PSTATE.IL = sB.regs.PSTATE.IL :=
      (pstate_IL_of_agree (fun l hl => kt l (List.mem_append_left _ hl))).symm
    have elb : (evalRegs t).PSTATE.EL = 0#2 := el
    have bt : sB.regs.PSTATE.BTYPE = 0#2 := startAt.bt
    have bt' := a.at1.bt
    simp only [OSWitness.Machine.userRegs, projRegs, el', elb, beq_self_eq_true, ite_true, m.sp,
      m.vec,
      x1, x2, x3, x4, x5, m.fpsr, n, z, c, v, bt', il]
    simp only [evalRegs, bt]
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
