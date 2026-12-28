/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.InsideMachine
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.FirstLoad
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Less.Fetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Landed
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.InsideStart

/-! The comparator on a = 5 and b = 3 * 2^64 + 7, interrupted after its first instruction. -/

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Less.Inside
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Repeated
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start (quiet0)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Less.Start
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideMachine
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.FirstLoad
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.HandlerRun
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideHandler (pc1)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Less.Fetch (g1 fetchOk)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned (sp0 features)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed (deployed)
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (Rs)
open CertiFFI.Programs.Signer.Runtime.EntryCard CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export
open OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy OSWitness.Contract
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std (State)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open Sail ArmFull ArmFull.Functions
open S3Rebuild S3RebuildCfg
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

/-- No translation of the start state asks for a table update. -/
theorem still : Still (seeReset sL) := by
  rw [sL_reset]
  intro v c p u a hc o
  rw [same.cfg] at hc
  rw [same.tr v c a hc] at o
  exact quiet0 v c p u a hc o

open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideStart (viewsEq back gprFree)

theorem empty : sL.regs = (initial .comparator ∅).regs := CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start.regsP _ _

theorem openedL : Open sL :=
  ⟨by rw [empty]; decide +kernel, (funext same.map).trans sameMap, zero⟩
theorem keysL : pacKeysOf sL = pacKeysOf state := by
  have a : ∀ m, pacKeysOf (initial .comparator m) = pacKeysOf (initial .comparator ∅) := fun _ => rfl
  exact (a memL).trans ((a CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start.memC).symm.trans Landed.keys)
theorem flatL : Base sL sL.regs := by
  refine ⟨fun l _ => LocAlg.copy_self l _, rfl, rfl, by rw [empty]; decide +kernel, ?_⟩
  have h : _get_PMBLIMITR_EL1_Type_E ((initial .comparator ∅).regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1 := by
    decide +kernel
  change _get_PMBLIMITR_EL1_Type_E (sL.regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1
  rw [empty]; exact h

/-- The registers the return is computed from: those of the start with the PC and the general
registers after the first instruction. -/
theorem eval : userR g1 sp0 pc1 = { sL.regs with _PC := pc1, gpr := g1 } := by rw [empty]; rfl

variable {e : LArgs} {v : State} {g : Rs}

section
variable (half : Halfway record e kernel sL v e.a.w0.toBitVec e.a.w1.toBitVec e.a.w2.toBitVec
  e.a.w3.toBitVec e.b.w0.toBitVec e.b.w1.toBitVec e.b.w2.toBitVec e.b.w3.toBitVec g)
include half

theorem loaded : Loaded sL v e.b.w0.toBitVec e.b.w1.toBitVec := firstLoad half.start still half.cycle

theorem frame : Comparator.Frame sL v := Comparator.frame_step (by decide) half.start half.cycle

theorem cfg (x : VA) : cfgAt v x = cfgAt sL x := by
  have h := (frame half).2.2.1.1 x
  rwa [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset,
    IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset] at h

theorem opened : Open v := by
  have old := openedL
  have views := viewsEq (loaded half).mem (cfg half)
  exact ⟨((loaded half).ps .I (by decide) (by decide)).trans old.unmasked,
    (funext fun x => (views x).1).trans old.map, fun i hi => (views _).2.trans (old.zero i hi)⟩

theorem profile : MachineProfile sL v := by
  have c := half.config
  unfold entryConfig EntryY.Config at c
  rw [ite_eq_left (InsideRun.level half.line)] at c
  exact c.1.2

theorem gprs (num : e.b = numB) : v.regs.gpr = g1 := by
  have h := (loaded half).gpr
  rw [num, empty] at h
  exact h

theorem pcs : v.regs._PC = pc1 := half.pc.trans (by decide +kernel)

theorem base (num : e.b = numB) : Base v (userR g1 sp0 pc1) := by
  have l := loaded half
  have p := (profile half).replay.1
  have el := InsideRun.level half.line
  have flat := flatL
  have dis : ∀ l ∈ kept, (Loc.bInt .SEE).overlaps l = false := by decide +kernel
  have seeV : Agree kept v.regs (seeReset v).regs := IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset dis v
  have pcg : Agree kept sL.regs (userR g1 sp0 pc1) := by
    have p : Agree kept sL.regs { sL.regs with _PC := pc1 } :=
      one (l := .field ._PC) (g := fun r => { r with _PC := pc1 })
        (by intro r; rfl) (by decide +kernel) _
    rw [eval]
    exact IsaWitness.Release.Export.CycleKeepsUser.agree_comp p (gprFree _ _)
  have kt : Agree kept sL.regs v.regs := by
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · have ag := (frame half).2.1 l (List.mem_append_left _ h)
      rw [sL_reset] at ag
      have one : Agree [l] sL.regs (seeReset v).regs := fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact ag
      have two : Agree [l] v.regs (seeReset v).regs := fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact seeV x hl
      exact IsaWitness.Release.Export.CycleKeepsUser.agree_comp one (back two) l (.head _)
    · have one : Agree [l] sL.regs (seeReset v).regs := fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact back p.fields x h
      have two : Agree [l] v.regs (seeReset v).regs := fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact seeV x hl
      exact IsaWitness.Release.Export.CycleKeepsUser.agree_comp one (back two) l (.head _)
  refine ⟨IsaWitness.Release.Export.CycleKeepsUser.agree_comp (back kt) pcg, ?_, ?_, ?_, ?_⟩
  · have bt0 : sL.regs.PSTATE.BTYPE = 0#2 := by rw [empty]; decide +kernel
    have el0 : sL.regs.PSTATE.EL = 0#2 := flat.el
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bt⟩ := half.line.1.2
    have bt' : v.regs.PSTATE.BTYPE = 0#2 := bt
    obtain ⟨n, z, c, o⟩ := l.flags
    have d : v.regs.PSTATE.DIT = sL.regs.PSTATE.DIT := l.ps .DIT (by decide) (by decide)
    have s : v.regs.PSTATE.SSBS = sL.regs.PSTATE.SSBS := l.ps .SSBS (by decide) (by decide)
    have i : v.regs.PSTATE.IL = sL.regs.PSTATE.IL := l.ps .IL (by decide) (by decide)
    rw [eval]
    simp only [OSWitness.Machine.userRegs, projRegs, el, el0, beq_self_eq_true, ite_true, l.sp,
      l.vec, l.fc, l.fs, l.rw, l.ro, n, z, c, o, d, s, i, bt', bt0, gprs half num, pcs half]
  · rw [eval]; exact p.debug.symm
  · rw [eval]; exact flat.el
  · rw [eval]; exact flat.spe

/-- The kernel really returns to the comparator's second instruction. -/
theorem returns (num : e.b = numB) : ∃ t, Return v t ∧ t ≠ v ∧ t.regs.gpr = g1 := by
  obtain ⟨t, res, regs, mem⟩ := InsideReturned.comes fetchOk
  have b := base half num
  obtain ⟨ret, see⟩ := Returned.ofList (mem.trans (loaded half).mem.symm)
    (Subsingleton.elim _ _) b regs
  have wide : ∀ k, k ≠ .ELR_EL2 → k ≠ .SPSR_EL2 →
      t.regs.bank_BitVec_64 k = sL.regs.bank_BitVec_64 k := fun k x y =>
    (see.wide k x y).trans (by rw [eval])
  refine ⟨t, ⟨⟨_, res⟩, ret, ?_, Eq.trans ?_ keysL, ?_⟩, ?moved, see.gpr⟩
  case moved =>
    intro eq
    have new : t.regs.bank_BitVec_64 .ELR_EL2 = pc1 := by rw [regs]; rfl
    have old := (loaded half).elr
    rw [← eq, new, empty] at old
    have no : pc1 ≠ (initial .comparator ∅).regs.bank_BitVec_64 .ELR_EL2 := by decide +kernel
    exact no old
  · have p : Register.__GIC_Pending.get (initial .comparator ∅).regs = none := by decide +kernel
    rw [regs]
    exact (Landed.written_quiet _ _ _ _ _).1.trans p
  · unfold pacKeysOf
    simp only [wide _ (show Bank_BitVec_64.APIAKeyHi_EL1 ≠ _ by decide) (by decide),
      wide _ (show Bank_BitVec_64.APIAKeyLo_EL1 ≠ _ by decide) (by decide),
      wide _ (show Bank_BitVec_64.APIBKeyHi_EL1 ≠ _ by decide) (by decide),
      wide _ (show Bank_BitVec_64.APIBKeyLo_EL1 ≠ _ by decide) (by decide),
      wide _ (show Bank_BitVec_64.APDAKeyHi_EL1 ≠ _ by decide) (by decide),
      wide _ (show Bank_BitVec_64.APDAKeyLo_EL1 ≠ _ by decide) (by decide),
      wide _ (show Bank_BitVec_64.APDBKeyHi_EL1 ≠ _ by decide) (by decide),
      wide _ (show Bank_BitVec_64.APDBKeyLo_EL1 ≠ _ by decide) (by decide),
      wide _ (show Bank_BitVec_64.APGAKeyHi_EL1 ≠ _ by decide) (by decide),
      wide _ (show Bank_BitVec_64.APGAKeyLo_EL1 ≠ _ by decide) (by decide)]
  · rw [see.ps, eval]; exact Landed.unmasked
end

/-- The comparator of the signer on two different numbers, a = 5 and b = 3 * 2^64 + 7, interrupted `n`
times for every `n` after its first instruction, on one machine. `v` is the state after that
instruction: the first step of the run ends in `v`. The instruction has loaded the words 7 and 3 into
X8 and X11, which were 0 before. `t` is the state after a real return from the kernel to the same place in the
program, with the two loaded values still there, and every interrupt step of the run ends in `t`. After the interrupts the
comparator runs its other instructions and answers 1, since a < b. The kernel code is artificial: one
return instruction, no handler. What the kernel runs between taking the interrupt and the return is
not part of the statement. The start is one concrete state built for this example, with the numbers
in its memory. The deployment is the signer's on the GB10, but with an empty program path, an empty
buffer list and every run admitted, so it is not the signer's real launch. -/
theorem comparatorLessInterrupted : ∃ v t, SailCycleV42 Rat sL v ∧ v.regs._PC = pc1 ∧
    Return v t ∧ t ≠ v ∧
    (sL.regs.gpr[8] = 0 ∧ sL.regs.gpr[11] = 0) ∧ (v.regs.gpr[8] = 7 ∧ v.regs.gpr[11] = 3) ∧
    (t.regs.gpr[8] = 7 ∧ t.regs.gpr[11] = 3) ∧ ∃ e : LArgs, e.pa = comparatorArg0 ∧ e.pb = comparatorArg1 ∧ e.ret = entry ∧
      XL record e kernel sL ∧ OnCore sL ∧ InitialAccess record kernel sL ∧ e.a = numA ∧ e.b = numB ∧
      ∃ M : RealSys, Physical record (deployed features) M
        IsaWitness.Chip.GB10.MemModel.gb10MemConfig sL ∧ ∀ n,
        ∃ xs ks ls u, RealPath M kernel sL xs ks ls kernel u ∧ Fetches xs ls ∧
          arrivals xs (ls.map Prod.snd) = n ∧
          (∃ us : List V1ProcessFrame.Source, (∀ o ∈ us, o = .user) ∧
            Interrupts n [.user] us xs (ls.map Prod.snd)) ∧
          CardReturned e.ret u ∧
          (∃ st, xs[0]? = some st ∧ st.pre = sL ∧ st.post = v) ∧
          (∀ a ∈ xs.zip (ls.map Prod.snd), ∀ x, a.2 = .entry x → a.1.post = t) ∧
          (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧ Observed xs ls ∧
          resultFrame record kernel sL (SignerFootprint record) 0
            (fun w => w = 1) kernel u ∧
          noDelta xs (ls.map Prod.snd) := by
  obtain ⟨e, za, zb, x, on, access, pa, pb, ret⟩ := ready
  obtain ⟨v, g, half⟩ := halfway ⟨x, on, access⟩
  obtain ⟨t, r, moved, same⟩ := returns half zb
  obtain ⟨M, phys, all⟩ := oneMachine (deployed features) IsaWitness.Chip.GB10.MemModel.gb10MemConfig
    ⟨x, on, access⟩ half (opened half) r
  have one : (e.a.lessThanBit e.b).toBitVec = 1 := by rw [za, zb]; decide +kernel
  rw [one] at all
  have now := gprs half zb
  exact ⟨v, t, half.cycle.1, pcs half, r, moved, by rw [empty]; decide +kernel,
    by rw [now]; decide +kernel, by rw [same]; decide +kernel, e, pa, pb, ret, x, on, access, za, zb, M, phys,
    all⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Less.Inside
