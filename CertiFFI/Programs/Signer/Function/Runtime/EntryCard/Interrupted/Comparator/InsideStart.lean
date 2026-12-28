/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.InsideMachine
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.FirstLoad
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.InsideFetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Landed

/-! The comparator interrupted after its first instruction. -/

open IsaWitness.Release.Export.Interrupt.Entry.Interrupted.AfterReturn (setBack)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideStart
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Repeated
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideMachine
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.FirstLoad
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.HandlerRun
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideHandler (pc1)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideFetch (g1 fetchOk)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned (sp0 features)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed (empty deployed)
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
theorem still : Still (seeReset sC) := by
  rw [sC_reset]
  intro v c p u a hc o
  rw [same.cfg] at hc
  rw [same.tr v c a hc] at o
  exact quiet0 v c p u a hc o

theorem viewsEq {s t : State} (m : t.mem = s.mem) (c : ∀ v, cfgAt t v = cfgAt s v) (v : VA) :
    userMap t v = userMap s v ∧ userMem t v = userMem s v := by
  have mm : memOf t = memOf s := by unfold memOf; rw [m]
  constructor
  · simp only [userMap, readTranslation, fetchTranslation, UserTranslation.readTranslation,
      UserTranslation.fetchTranslation, el0ReadPA?, el0FetchPA?, el0Write?, c, mm]
  · simp only [userMem, el0ReadByte?, c, mm, m]

theorem back {ls : List Loc} {a b : Regs} (h : Agree ls a b) : Agree ls b a := fun l hl =>
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm (l := l)
    (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact h x hl) l (.head _)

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
theorem gprFree (r : Regs) (g : Vector (BitVec 64) 31) : Agree kept r { r with gpr := g } := by
  have all : ∀ l ∈ kept, plain l = true := by decide +kernel
  intro l hl
  have p := all l hl
  clear all hl
  cases l <;> first
    | (exact Bool.noConfusion p)
    | (rename_i f; cases f <;> rfl)
    | (simp only [Loc.copy]; rw [setBack])
    | (simp only [Loc.copy, setSelf])
    | rfl

/-- The registers the return is computed from: those of the start with the PC and the general
registers after the first instruction. -/
theorem eval : userR g1 sp0 pc1 = { sC.regs with _PC := pc1, gpr := g1 } := by rw [empty]; rfl

variable {e : LArgs} {v : State} {g : Rs}

section
variable (half : Halfway record e kernel sC v e.a.w0.toBitVec e.a.w1.toBitVec e.a.w2.toBitVec
  e.a.w3.toBitVec e.b.w0.toBitVec e.b.w1.toBitVec e.b.w2.toBitVec e.b.w3.toBitVec g)
include half

theorem loaded : Loaded sC v e.b.w0.toBitVec e.b.w1.toBitVec := firstLoad half.start still half.cycle

theorem frame : Comparator.Frame sC v := Comparator.frame_step (by decide) half.start half.cycle

theorem cfg (x : VA) : cfgAt v x = cfgAt sC x := by
  have h := (frame half).2.2.1.1 x
  rwa [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset,
    IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset] at h

theorem opened : Open v := by
  have old := CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed.opened
  have views := viewsEq (loaded half).mem (cfg half)
  exact ⟨((loaded half).ps .I (by decide) (by decide)).trans old.unmasked,
    (funext fun x => (views x).1).trans old.map, fun i hi => (views _).2.trans (old.zero i hi)⟩

theorem profile : MachineProfile sC v := by
  have c := half.config
  unfold entryConfig EntryY.Config at c
  rw [ite_eq_left (InsideRun.level half.line)] at c
  exact c.1.2

theorem gprs (zero : e.b = Inputs.zeroWords) : v.regs.gpr = g1 := by
  have h := (loaded half).gpr
  rw [zero, empty] at h
  exact h

theorem pcs : v.regs._PC = pc1 := half.pc.trans (by decide +kernel)

theorem base (zero : e.b = Inputs.zeroWords) : Base v (userR g1 sp0 pc1) := by
  have l := loaded half
  have p := (profile half).replay.1
  have el := InsideRun.level half.line
  have flat := CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed.base
  have dis : ∀ l ∈ kept, (Loc.bInt .SEE).overlaps l = false := by decide +kernel
  have seeV : Agree kept v.regs (seeReset v).regs := IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset dis v
  have pcg : Agree kept sC.regs (userR g1 sp0 pc1) := by
    have p : Agree kept sC.regs { sC.regs with _PC := pc1 } :=
      one (l := .field ._PC) (g := fun r => { r with _PC := pc1 })
        (by intro r; rfl) (by decide +kernel) _
    rw [eval]
    exact IsaWitness.Release.Export.CycleKeepsUser.agree_comp p (gprFree _ _)
  have kt : Agree kept sC.regs v.regs := by
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · have ag := (frame half).2.1 l (List.mem_append_left _ h)
      rw [sC_reset] at ag
      have one : Agree [l] sC.regs (seeReset v).regs := fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact ag
      have two : Agree [l] v.regs (seeReset v).regs := fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact seeV x hl
      exact IsaWitness.Release.Export.CycleKeepsUser.agree_comp one (back two) l (.head _)
    · have one : Agree [l] sC.regs (seeReset v).regs := fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact back p.fields x h
      have two : Agree [l] v.regs (seeReset v).regs := fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact seeV x hl
      exact IsaWitness.Release.Export.CycleKeepsUser.agree_comp one (back two) l (.head _)
  refine ⟨IsaWitness.Release.Export.CycleKeepsUser.agree_comp (back kt) pcg, ?_, ?_, ?_, ?_⟩
  · have bt0 : sC.regs.PSTATE.BTYPE = 0#2 := by rw [empty]; decide +kernel
    have el0 : sC.regs.PSTATE.EL = 0#2 := flat.el
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bt⟩ := half.line.1.2
    have bt' : v.regs.PSTATE.BTYPE = 0#2 := bt
    obtain ⟨n, z, c, o⟩ := l.flags
    have d : v.regs.PSTATE.DIT = sC.regs.PSTATE.DIT := l.ps .DIT (by decide) (by decide)
    have s : v.regs.PSTATE.SSBS = sC.regs.PSTATE.SSBS := l.ps .SSBS (by decide) (by decide)
    have i : v.regs.PSTATE.IL = sC.regs.PSTATE.IL := l.ps .IL (by decide) (by decide)
    rw [eval]
    simp only [OSWitness.Machine.userRegs, projRegs, el, el0, beq_self_eq_true, ite_true, l.sp,
      l.vec, l.fc, l.fs, l.rw, l.ro, n, z, c, o, d, s, i, bt', bt0, gprs half zero, pcs half]
  · rw [eval]; exact p.debug.symm
  · rw [eval]; exact flat.el
  · rw [eval]; exact flat.spe

/-- The kernel really returns to the comparator's second instruction. -/
theorem returns (zero : e.b = Inputs.zeroWords) : ∃ t, Return v t ∧ t ≠ v := by
  obtain ⟨t, res, regs, mem⟩ := InsideReturned.comes fetchOk
  have b := base half zero
  obtain ⟨ret, see⟩ := Returned.ofList (mem.trans (loaded half).mem.symm)
    (Subsingleton.elim _ _) b regs
  have wide : ∀ k, k ≠ .ELR_EL2 → k ≠ .SPSR_EL2 →
      t.regs.bank_BitVec_64 k = sC.regs.bank_BitVec_64 k := fun k x y =>
    (see.wide k x y).trans (by rw [eval])
  refine ⟨t, ⟨⟨_, res⟩, ret, ?_, Eq.trans ?_ Landed.keys, ?_⟩, ?moved⟩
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

/-- The comparator of the signer, interrupted `n` times for every `n` after its first instruction,
on one machine. `v` is the state after that instruction: the first step of the run ends in `v`. `t`
is the state after a real return from the kernel to the same place in the program, and every interrupt
step of the run ends in `t`. After the interrupts the comparator runs its other instructions and gives
its result.

The kernel code is artificial: one return instruction, no handler. The statement does not say what the
kernel runs between taking the interrupt and the return. The start is one concrete state built for this
example. Both inputs are the number 0, read from memory, so the comparator answers 0. The two registers
that the first instruction loads were 0 before and are 0 after (this is not in the statement). So among
the general registers and the PC only the PC changes: the example does not show that freshly loaded
values survive the interrupt. The deployment is the signer's on the GB10, but with an empty program
path, an empty buffer list and every run admitted, so it is not the signer's real launch. -/
theorem comparatorInterruptedInside : ∃ v t, SailCycleV42 Rat sC v ∧ v.regs._PC = pc1 ∧
    Return v t ∧ t ≠ v ∧ ∃ e : LArgs, e.pa = comparatorArg0 ∧ e.pb = comparatorArg1 ∧ e.ret = entry ∧
      XL record e kernel sC ∧ OnCore sC ∧ InitialAccess record kernel sC ∧
      e.a = Inputs.zeroWords ∧ e.b = Inputs.zeroWords ∧
      ∃ M : RealSys, Physical record (deployed features) M
        IsaWitness.Chip.GB10.MemModel.gb10MemConfig sC ∧ ∀ n,
        ∃ xs ks ls u, RealPath M kernel sC xs ks ls kernel u ∧ Fetches xs ls ∧
          arrivals xs (ls.map Prod.snd) = n ∧
          (∃ us : List V1ProcessFrame.Source, (∀ o ∈ us, o = .user) ∧
            Interrupts n [.user] us xs (ls.map Prod.snd)) ∧
          CardReturned e.ret u ∧
          (∃ st, xs[0]? = some st ∧ st.pre = sC ∧ st.post = v) ∧
          (∀ a ∈ xs.zip (ls.map Prod.snd), ∀ x, a.2 = .entry x → a.1.post = t) ∧
          (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧ Observed xs ls ∧
          resultFrame record kernel sC (SignerFootprint record) 0
            (fun w => w = (e.a.lessThanBit e.b).toBitVec) kernel u ∧
          noDelta xs (ls.map Prod.snd) := by
  obtain ⟨e, x, on, access, pa, pb, ret⟩ := ready
  obtain ⟨za, zb⟩ := Inputs.inputs x pa pb
  obtain ⟨v, g, half⟩ := halfway ⟨x, on, access⟩
  obtain ⟨t, r, moved⟩ := returns half zb
  obtain ⟨M, phys, all⟩ := oneMachine (deployed features) IsaWitness.Chip.GB10.MemModel.gb10MemConfig
    ⟨x, on, access⟩ half (opened half) r
  exact ⟨v, t, half.cycle.1, pcs half, r, moved, e, pa, pb, ret, x, on, access, za, zb, M, phys, all⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideStart
