/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem jointAtReturn {g : Setup} {a : Input} (r : LaunchRecord) (D : DeploymentConstraints r.os) (img : Image)
    (k : LinuxK) {s xs e t ys z} (initial : s.regs.PSTATE.EL = 0#2)
    (preSteps : Steps s xs e) (cyc : SailCycleV42 Rat e t)
    (el : e.regs.PSTATE.EL = 0#2) (post : t.regs.PSTATE.EL = 0#2)
    (log : Logged e t) (tail : Steps t ys z)
    (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : VA)
    (distinct : pa ≠ pb) (al : pa.toNat % 8 = 0) (bl : pb.toNat % 8 = 0)
    (ent : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 (addr r Facts.lessThanBitOff) pa pb ret r.base img (userSide e))
    (sealedAt : Sealed r.base Facts.sealOff (userSide e))
    (foot : ∀ x, InFc (addr r Facts.lessThanBitOff) pa pb x → SignerFootprint r x)
    (first : ∀ a ∈ e :: ys, ¬ CardReturned ret a)
    (returned : CardReturned ret z) (x : X g a r k s)
    (fixed : BodyAt r img s (edges r.main z (xs ++ e :: ys)) (List.replicate ((xs ++ e :: ys).length+1) k)) :
    Joint g a r D img := by
  have run := CertiFFI.Card.Walk.Steps.cons cyc post log tail
  have p := preSteps.append run
  let seq := edges r.main z (xs ++ e :: ys)
  let ks := List.replicate ((xs ++ e :: ys).length+1) k
  let stop := (xs ++ e :: ys).length
  apply jointOfSteps x initial p fixed
  intro v view
  have trust := window (r := r) rfl view fixed
  have card := CertiFFI.Programs.Signer.Function.Card.LessThanBitClose.card_viewFrame_closed
    (vvar := r.vvar) (vdso := r.vdso) (fa := r.fa) (D := D) (tidOf := r.tidOf)
    (main := r.main) (F := SignerFootprint r) (addr r Facts.lessThanBitOff) r.base img
    Facts.sealOff (fun _ h => h.1) _ k _ v view.length trust
  have ve : v = ks := viewEq r view
  subst v
  obtain ⟨he,ht,hz,len⟩ := splitView r.main preSteps run tail
  have lt : xs.length < stop := by unfold stop; simp
  have win := firstWindow r.main preSteps run first
  have atK (i : Nat) (hi : i ≤ stop) : ks[i]? = some k := by
    unfold ks; unfold stop at hi; rw [List.getElem?_replicate,ite_eq_left (by omega)]
  rw [← prev r s _ k] at he hz
  have go := card xs.length e k a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret he (atK _ (Nat.le_of_lt lt))
    el ent sealedAt foot
  have pre : InWindow (runOf r.vvar r.vdso r.fa r.main s seq k) r.main (threadStates seq r.main)
      xs.length ret stop := by
    refine ⟨win.1,fun j u l h hu => win.2 j u l h ?_⟩
    rw [prev r] at hu; exact hu
  have nstop := fun j (lo : xs.length ≤ j) (hi : j < stop) => noStop r k initial p win lo hi ks (fun m w =>
    w.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3 ∧
    CertiFFI.Card.CardFrame r.os.space (SignerFootprint r) (fun _ => False) 0 k (userSide e) m (userSide w))
  have atEnd := go stop pre (Nat.le_of_eq len.symm) (fun n _ _ => noBlock r D k p ks n) nstop
  have atStart := go xs.length ⟨Nat.le_refl _,fun _ _ lo hi => by omega⟩
    (Nat.le_trans (Nat.le_of_lt lt) (Nat.le_of_eq len.symm))
    (fun n _ _ => noBlock r D k p ks n) (fun _ lo hi => by omega)
  rcases atStart.1 e k he (atK _ (Nat.le_of_lt lt)) with ⟨quiet,bodyX⟩ | bad
  · rcases atEnd.1 z k hz (atK stop (Nat.le_refl _)) with ⟨_,⟨j,hj,pc,_,_⟩,_⟩ | ⟨_,value,frame⟩ | bad
    · exact (ent.retLine ⟨j,hj,returned.2.symm.trans pc⟩).elim
    · have cut := trust xs.length e a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret he el ent sealedAt
      have sys := cut.2.1 xs.length e ⟨Nat.le_refl _,fun _ _ lo hi => by omega⟩ he el
      have writes := atEnd.2 xs.length e t k k k e (Nat.le_refl _) lt he ht
        (atK _ (Nat.le_of_lt lt)) (atK _ lt) (.done ⟨rfl,rfl⟩)
        (fun _ => ⟨sys.1,sys.2,rfl,fun _ => rfl,fun _ _ => rfl⟩) cyc el post
      exact exercisePath r D img k initial preSteps cyc el post log tail a0 a1 a2 a3 b0 b1 b2 b3
        pa pb ret distinct al bl ent sealedAt foot quiet bodyX sys.1 sys.2 writes first returned value frame ks view
    · exact (bad returned.1).elim
  · exact (nstop xs.length (Nat.le_refl _) lt e k he (atK _ (Nat.le_of_lt lt)) bad).elim

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
