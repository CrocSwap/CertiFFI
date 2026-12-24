/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferSail
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferFramed
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResident
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Index
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Progress
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Advance
public import CertiFFI.Programs.Signer.Function.Runtime.Link.ExercisePath
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false
set_option maxRecDepth 1500
set_option maxHeartbeats 500000
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Standard.V1ProcessFrame
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware
open IsaWitness.Std.UserView CertiFFI.Card.Rules.Std.UserView.Abi
open CertiFFI.Card.OS.Standard.V1Join
open LinkConsumers
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_Regime
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance high] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open CertiFFI.Card.Rules.Std.UserView.Abi CertiFFI.Card.OS.Standard.V1Join
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open IsaWitness.Std.UserView IsaWitness.Std.Cycle

open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Run

theorem nextQuiet {a0 a1 a2 a3 b0 b1 b2 b3 : VA} {g : Rs} {j : Nat} {s t : State}
    (hj : j < 35)
    (inv : Inv I0 hI0 (real := Rat) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g j s)
    (hq : QuietPend s.regs) (hc : UserCycle Rat Words.invNoLs64 s t) :
    QuietPend t.regs := by
  obtain ⟨_,_,_,start,avoid,_⟩ := EntryTransfer.frame_of_ready hj inv.2 hc.1 hc.2.2.2
  have hag := next_agree start avoid hc
  obtain ⟨c0, acc0, H, _⟩ := inv.2
  have hc0 : ∃ c1, Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c1 := by
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c0, hs.cfg⟩
  obtain ⟨c1, hc1⟩ := hc0
  obtain ⟨_, hhcr, _⟩ := CardJoinKit.host_of_rebuildAgree hc1 hag
  have hh : ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get s.regs := hhcr
  refine ⟨?_, by rw [hh]; exact hq.2⟩
  rcases GicPendingMono.instrCycle_gicPendingMono hc with h | h
  · exact h
  · rw [h]; exact hq.1

private theorem noEret : ∀ k : Nat, k < 34 → (words k).extractLsb' 12 20 ≠ eretTop := by decide

theorem comparator (a0 a1 a2 a3 b0 b1 b2 b3 base : VA) (g : Rs)
    (out : ¬ InLine base 35 g.x30) (low : g.x30.toNat < 2 ^ 55) :
    ∀ left j : Nat, j + left = 34 → ∀ s : State,
    s.regs._PC = base + BitVec.ofNat 64 (4*j) →
    Inv I0 hI0 (real := Rat) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g j s →
    XView base g.x0 g.x1 a0 a1 a2 a3 b0 b1 b2 b3 s →
    CardEntryS base g.x0 g.x1 s → ResidentX base g.x0 g.x1 s → QuietPend s.regs →
    ∃ ys z, Steps s (s :: ys) z ∧ ys.length = left ∧ CardReturned g.x30 z ∧
      (∀ u ∈ s :: ys, ¬ CardReturned g.x30 u) ∧
      (∀ u ∈ ys ++ [z], u.regs._PC ≠ base) ∧
      (∀ u ∈ s :: ys ++ [z], CardEntryS base g.x0 g.x1 u ∧ ResidentX base g.x0 g.x1 u) := by
  have clean := CanonDraws.canon_seeClean (I := I0) (hI := hI0)
  have draws := CanonDraws.canon_drawsSafe (I := I0) (hI := hI0) Rat
  have safe := card_stepSafeW I0 hI0 Words.invNoLs64 IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩ clean draws
    a0 a1 a2 a3 b0 b1 b2 b3 base g out low
    (fun k hk => Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all k hk))
    (fun k hk => noEret k (by omega)) Words.invNoLs64_of_full
  intro left
  induction left using Nat.strongRecOn with
  | ind left ih =>
    intro j sum s pc inv xv sys res quiet
    have hj : j < 35 := by omega
    have line : InLine base 35 s.regs._PC := ⟨j,hj,pc⟩
    have nr : ¬ CardReturned g.x30 s := fun h => out (h.2 ▸ line)
    obtain ⟨t,cycle⟩ := Progress.progress I0 hI0 Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g base g.x30
      (fun _ => True) IsaWitness.Export.S4.s4_fetchInstr out _ s line rfl (.inl ⟨j,hj,pc,inv⟩) quiet
    obtain ⟨_,_,_,start,av,_⟩ := EntryTransfer.frame_of_ready hj inv.2 cycle.1 cycle.2.2.2
    have post := EntryTransfer.after_frame_resident sys res start av cycle
    obtain ⟨next,rank⟩ := safe _ s t line rfl (.inl ⟨j,hj,pc,inv,xv⟩) cycle
    have join {xs z} (tail : Steps t xs z) : Steps s (s :: xs) z :=
      .cons cycle.1 cycle.2.2.2 (logged cycle.1) tail
    by_cases last : j = 34
    · subst j
      have ret : t.regs._PC = g.x30 := by
        rcases rank with h | ⟨⟨i,hi,hpc⟩,lt⟩
        · exact h
        · unfold lineRank at lt
          rw [hpc,pc,idx_of (n := 35) (by decide) hi,idx_of (n := 35) (by decide) (by decide : 34 < 35)] at lt
          omega
      refine ⟨[],t,join (.nil _),by simp;omega,⟨cycle.2.2.2,ret⟩,by simpa using nr,?_,?_⟩
      · simp only [List.nil_append,List.mem_singleton,forall_eq,ret]
        exact fun h => out ⟨0,by decide,by simp [h]⟩
      · simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
        rintro u (rfl|rfl)
        · exact ⟨sys,res⟩
        · exact post
    · have h : j+1 < 35 := by omega
      obtain ⟨hp,_⟩ := bodyAll I0 hI0 Words.invNoLs64 IsaWitness.Export.C2.cfgAtControlLocal
        IsaWitness.Export.S4.s4_fetchInstr ⟨IsaWitness.Export.CallNoSee.primNoSee_call
          IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩ clean draws
        a0 a1 a2 a3 b0 b1 b2 b3 g j h s t inv cycle
      have adv : t.regs._PC = base + BitVec.ofNat 64 (4*(j+1)) := by rw [hp]; exact pc_next _ _ j pc
      rcases next with ⟨i,hi,hpc,iv,x⟩ | ⟨ret,_⟩
      · have eq := idx_inj h hi (adv.symm.trans hpc)
        subst i
        obtain ⟨ys,z,steps,len,done,first,late,ok⟩ := ih (left-1) (by omega) (j+1) (by omega)
          t adv iv x post.1 post.2 (nextQuiet hj inv quiet cycle)
        refine ⟨t :: ys,z,join steps,by rw [List.length_cons];omega,done,?_,?_,?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl|m
          · exact nr
          · exact first _ m
        · intro u hu
          rcases List.mem_cons.mp hu with rfl|m
          · intro bad
            have eq := idx_inj h (by decide : 0 < 35) (adv.symm.trans (by simp [bad]))
            omega
          · exact late _ m
        · intro u hu
          rcases List.mem_cons.mp hu with rfl|m
          · exact ⟨sys,res⟩
          · exact ok _ m
      · exact (out ⟨j+1,h,ret.symm.trans adv⟩).elim

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
