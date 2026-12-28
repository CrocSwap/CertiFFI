/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.InsideRun
public import CertiFFI.Card.Walk.ReplayBound

/-! A run that goes on after an interrupt, step by step beside the uninterrupted run. -/

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep
open OSWitness.Standard.V1ProcessFrame (Source)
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

open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideRun (same_pc)

variable {r : LaunchRecord} {s u v z w : State} {k l l' : LinuxK} {P : VA → Prop} {atomic : Edge}
  {E : Env}

/-- The conditions of the recorded machine hold all along a supported run. -/
theorem carried {xs : List RunStep} {ks : List LinuxK} {os : List Source}
    (path : PathOf (user r.main) k u xs ks os l z)
    (all : Supported P (entryConfig r P (MachineProfile s)) k xs)
    (init : entryConfig r P (MachineProfile s) k u) :
    entryConfig r P (MachineProfile s) k z := by
  induction path with
  | nil => exact init
  | @cons k _ _ _ _ p _ _ _ _ eq step _ ih =>
    obtain ⟨_, _, _, _, rfl, cy, el, last⟩ := step
    subst eq
    have self : Same P k p.pre k p.pre := ⟨rfl, fun _ _ => rfl⟩
    have supply := all p (.head _)
    exact ih (fun p h => all p (.tail _ h))
      (supply.cycle init k p init (.inl rfl) self.near cy el last).2.2

/-- A completed run from `v`, which a program cannot tell from the state `u` of the uninterrupted
run `ref`, is a run of the recorded machine. No new facts about its steps are needed. -/
theorem follow (facts : CoreFacts s.regs) {ps : List RunStep} {ks : List LinuxK} {os : List Source}
    (ref : PathOf (user r.main) k u ps ks os l z)
    (done : CardReturned E.ret z) (first : ∀ p ∈ ps, ¬ CardReturned E.ret p.pre)
    (all : Supported P (entryConfig r P (MachineProfile s)) k ps)
    (cu : entryConfig r P (MachineProfile s) k u)
    (cv : entryConfig r P (MachineProfile s) k v) (same : Same P k u k v)
    (el : v.regs.PSTATE.EL = 0#2)
    {xs : List RunStep} {qs : List LinuxK} {ns : List Source}
    (own : PathOf (cycleEdge r.main) k v xs qs ns l' w) (each : ∀ st ∈ xs, Within E st)
    (stop : w.regs._PC = E.ret) :
    ∃ ts ls, PathOf (recordedSys r.main atomic).step k v xs ts ls k w ∧
      (∀ o ∈ ls, o.2 = .user) ∧ (∀ st ∈ xs, NoResidual.AtFetch st.pre) ∧
      CardReturned E.ret w ∧ ∀ st ∈ xs, ¬ CardReturned E.ret st.pre := by
  induction own generalizing u ps ks os with
  | nil => exact ⟨_, [], .nil _ _, by simp, by simp, ⟨el, stop⟩, by simp⟩
  | @cons k _ _ _ _ q _ _ _ _ eq step _ ih =>
    have whole := step
    obtain ⟨rfl, _, _, _, rfl, cyc, _, lastq⟩ := step
    subst eq
    have inside := each q (.head _)
    cases ref with
    | nil => exact absurd ((same_pc same.regs done.1 el).trans done.2) inside.1
    | @cons _ _ _ _ _ p _ _ _ _ eq step rest =>
      obtain ⟨rfl, _, _, _, rfl, cy, elp, last⟩ := step
      subst eq
      have supply := all p (.head _)
      have clean := FirstReturn.Replay.clean inside
      have off := supply.fetch cu _ q cv (.inr clean) same.near el
      obtain ⟨same', _, cw⟩ := supply.cycle cu _ q cv (.inr clean) same.near cyc el lastq
      have self : Same P k p.pre k p.pre := ⟨rfl, fun _ _ => rfl⟩
      have cp := (supply.cycle cu _ p cu (.inl rfl) self.near cy elp last).2.2
      obtain ⟨c, edge⟩ := recordedStep (atomic := atomic) facts whole cv off
      obtain ⟨ts, ls, tail, users, cleans, ret, firsts⟩ :=
        ih rest (fun p h => first p (.tail _ h)) (fun p h => all p (.tail _ h)) cp cw same' lastq
          (fun st h => each st (.tail _ h)) stop
      refine ⟨_, _, .cons rfl edge tail, ?_, ?_, ret, ?_⟩
      · intro o mem
        rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · exact users o mem
      · intro st mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact clean
        · exact cleans st mem
      · intro st mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact fun ret => inside.1 ret.2
        · exact firsts st mem

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
end
