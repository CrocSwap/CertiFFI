/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Inside
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Repeated
import CertiFFI.Card.Bridge.Release.Export.TwoRunSeeReset

/-! The comparator goes on from a state inside it, on a machine with recorded user cycles. -/

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideRun
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep
open OSWitness.Standard.V1ProcessFrame (Source)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator (Running)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std (State)
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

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

variable {r : LaunchRecord} {s u v z : State} {k l : LinuxK} {P : VA → Prop} {atomic : Edge}
  {base a0 a1 a2 a3 b0 b1 b2 b3 : VA} {g : Rs} {j : Nat}

theorem level (line : Running base a0 a1 a2 a3 b0 b1 b2 b3 g j v) : v.regs.PSTATE.EL = 0#2 := by
  obtain ⟨_, _, _, B⟩ := start_of_ready I0 hI0 Words.invNoLs64
    a0 a1 a2 a3 b0 b1 b2 b3 j v line.1.2
  exact B.H.ready.el0

theorem atFetch (line : Running base a0 a1 a2 a3 b0 b1 b2 b3 g j v) : NoResidual.AtFetch v := by
  obtain ⟨c, acc, _, B⟩ := start_of_ready I0 hI0 Words.invNoLs64
    a0 a1 a2 a3 b0 b1 b2 b3 j v line.1.2
  have h := reachFetchHyp B.H
  refine ⟨c, acc, ?_, (IsaWitness.Release.Export.TwoRunSeeReset.ifetchAcc_seeReset v).symm.trans
    h.hacc, h.noResidual⟩
  apply (IsaWitness.Release.Export.TwoRunSeeReset.cfgAt_seeReset v v.regs._PC).symm.trans
  cases h.tr with
  | mapped h _ _ => exact h.cfg
  | fault _ _ h _ _ => exact h.cfg

/-- Some instruction cycle from a running state completes. -/
theorem steps (outside : ¬ InLine base 35 g.x30) (hj : j < 35)
    (pc : v.regs._PC = base + BitVec.ofNat 64 (4 * j))
    (line : Running base a0 a1 a2 a3 b0 b1 b2 b3 g j v) (quiet : QuietPend v.regs) :
    ∃ w, UserCycle Rat Words.invNoLs64 v w :=
  Progress.progress I0 hI0 (real := Rat) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g
    base g.x30 (Final a0 a1 a2 a3 b0 b1 b2 b3 g) CT0WF.s4_fetchInstr
    outside _ v ⟨j, hj, rfl⟩ pc (.inl ⟨j, hj, rfl, line.1⟩) quiet

/-- Returned, or before instruction `j` for some `j`. -/
def Where (base a0 a1 a2 a3 b0 b1 b2 b3 : VA) (g : Rs) (v : State) : Prop :=
  CardReturned g.x30 v ∨ ∃ j < 35, v.regs._PC = base + BitVec.ofNat 64 (4 * j) ∧
    Running base a0 a1 a2 a3 b0 b1 b2 b3 g j v ∧ QuietPend v.regs

theorem Where.next (outside : ¬ InLine base 35 g.x30) (low : g.x30.toNat < 2 ^ 55) (hj : j < 35)
    (pc : v.regs._PC = base + BitVec.ofNat 64 (4 * j))
    (line : Running base a0 a1 a2 a3 b0 b1 b2 b3 g j v) (quiet : QuietPend v.regs)
    (step : UserCycle Rat Words.invNoLs64 v z) :
    Where base a0 a1 a2 a3 b0 b1 b2 b3 g z := by
  obtain ⟨more, last⟩ := Comparator.line_step outside low hj pc line step
  by_cases lt : j + 1 < 35
  · obtain ⟨pc', line'⟩ := more lt
    exact .inr ⟨j + 1, lt, pc', line', Comparator.quiet_step hj line step quiet⟩
  · exact .inl ⟨step.2.2.2, (last (by omega)).1⟩

theorem same_pc (same : userRegs u = userRegs v) (a : u.regs.PSTATE.EL = 0#2)
    (b : v.regs.PSTATE.EL = 0#2) : v.regs._PC = u.regs._PC :=
  (el0_regs_of_userSide a b same.symm).1

/-- The comparator goes on from `v`, which a program cannot tell from the state `u` of an
uninterrupted run. -/
theorem goesOn (outside : ¬ InLine base 35 g.x30) (low : g.x30.toNat < 2 ^ 55)
    (facts : CoreFacts s.regs)
    {ps : List RunStep} {ks : List LinuxK} {os : List Source}
    (ref : PathOf (user r.main) k u ps ks os l z)
    (done : CardReturned g.x30 z) (first : ∀ p ∈ ps, ¬ CardReturned g.x30 p.pre)
    (all : Supported P (entryConfig r P (MachineProfile s)) k ps)
    (cu : entryConfig r P (MachineProfile s) k u)
    (cv : entryConfig r P (MachineProfile s) k v) (same : Same P k u k v)
    (at_ : Where base a0 a1 a2 a3 b0 b1 b2 b3 g v) :
    ∃ xs qs ls t, PathOf (recordedSys r.main atomic).step k v xs qs ls k t ∧
      (∀ o ∈ ls, o.2 = .user) ∧ (∀ st ∈ xs, NoResidual.AtFetch st.pre) ∧
      CardReturned g.x30 t ∧ ∀ st ∈ xs, ¬ CardReturned g.x30 st.pre := by
  induction ref generalizing v with
  | nil =>
    refine ⟨[], _, [], v, .nil _ _, by simp, by simp, ?_, by simp⟩
    rcases at_ with ret | ⟨j, _, _, line, _⟩
    · exact ret
    · exact ⟨level line, (same_pc same.regs done.1 (level line)).trans done.2⟩
  | @cons k _ _ _ _ p _ _ _ _ eq step _ ih =>
    obtain ⟨_, _, _, _, rfl, cy, el, last⟩ := step
    subst eq
    have early := first p (.head _)
    rcases at_ with ret | ⟨j, hj, pc, line, quiet⟩
    · exact absurd ⟨el, (same_pc same.regs el ret.1).symm.trans ret.2⟩ early
    obtain ⟨w, cyc⟩ := steps outside hj pc line quiet
    let st : RunStep := ⟨r.main, false, .cycle, v, w⟩
    have whole : user r.main k st .user k :=
      ⟨rfl, rfl, rfl, rfl, rfl, cyc.1, level line, cyc.2.2.2⟩
    have supply := all p (.head _)
    have clean := atFetch line
    have off := supply.fetch cu k st cv (.inr clean) same.near (level line)
    obtain ⟨same', _, cw⟩ := supply.cycle cu k st cv (.inr clean) same.near cyc.1 (level line)
      cyc.2.2.2
    have self : Same P k p.pre k p.pre := ⟨rfl, fun _ _ => rfl⟩
    have cp := (supply.cycle cu k p cu (.inl rfl) self.near cy el last).2.2
    obtain ⟨c, edge⟩ := recordedStep (atomic := atomic) facts whole cv off
    obtain ⟨xs, qs, ls, t, tail, users, cleans, ret, firsts⟩ :=
      ih done (fun p h => first p (.tail _ h)) (fun p h => all p (.tail _ h)) cp cw same'
        (Where.next outside low hj pc line quiet cyc)
    refine ⟨st :: xs, _, _, t, .cons rfl edge tail, ?_, ?_, ret, ?_⟩
    · intro o mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · exact users o mem
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact clean
      · exact cleans q mem
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | mem
      · intro ret
        exact early ⟨el, (same_pc same.regs el ret.1).symm.trans ret.2⟩
      · exact firsts q mem

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideRun
end
