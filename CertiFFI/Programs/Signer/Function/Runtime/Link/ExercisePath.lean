/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Position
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

/-- Exercise the first comparator instruction. The final state is its first
return. The body invariant still ranges over every eligible entry. -/
theorem exercisePath (r : LaunchRecord) (D : DeploymentConstraints r.os) (img : Image)
    (k : LinuxK) {s xs e t ys z} (initial : s.regs.PSTATE.EL = 0#2)
    (preSteps : Steps s xs e) (cyc : SailCycleV42 Rat e t)
    (el : e.regs.PSTATE.EL = 0#2) (post : t.regs.PSTATE.EL = 0#2)
    (log : Logged e t) (tail : Steps t ys z)
    (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : VA)
    (distinct : pa ≠ pb) (al : pa.toNat % 8 = 0) (bl : pb.toNat % 8 = 0)
    (ent : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 (addr r Facts.lessThanBitOff) pa pb ret r.base img (userSide e))
    (sealedAt : Sealed r.base Facts.sealOff (userSide e))
    (foot : ∀ x, InFc (addr r Facts.lessThanBitOff) pa pb x → SignerFootprint r x)
    (quiet : LinuxQuiet (r.tidOf r.main) (SignerFootprint r) k (userSide e))
    (bodyX : BodyXV I0 hI0 (real := Rat) Words.invNoLs64
      (XView (addr r Facts.lessThanBitOff) pa pb a0 a1 a2 a3 b0 b1 b2 b3)
      a0 a1 a2 a3 b0 b1 b2 b3 (addr r Facts.lessThanBitOff) (track e.regs.gpr) e)
    (sys : CardEntryS (addr r Facts.lessThanBitOff) pa pb e)
    (res : ResidentX (addr r Facts.lessThanBitOff) pa pb e)
    (writes : CertiFFI.Card.CardOwnWrites (fun _ => False) (CertiFFI.Card.OS.Standard.abiView (userSide e)).sp 0
      (userSide e) (userSide t))
    (first : ∀ a ∈ e :: ys, ¬ CardReturned ret a)
    (returned : CardReturned ret z) (value : z.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3)
    (frame : CertiFFI.Card.CardFrame r.os.space (SignerFootprint r) (fun _ => False) 0 k (userSide e) k (userSide z)) :
    let seq := edges r.main z (xs ++ e :: ys)
    let ks := List.replicate ((xs ++ e :: ys).length+1) k
    ∀ v, IndexedView r.os Rat D (r.tidOf r.main) r.main s k seq ks v k z →
      ModelExercise r D img k s seq ks (labels r.main seq) k z v := by
  intro seq ks v view
  have run := CertiFFI.Card.Walk.Steps.cons cyc post log tail
  have p := preSteps.append run
  have ve : v = ks := viewEq r view
  subst v
  obtain ⟨he,ht,hz,len⟩ := splitView r.main preSteps run tail
  have lt : xs.length < (xs ++ e :: ys).length := by simp
  have win := firstWindow r.main preSteps run first
  have atK (i : Nat) (hi : i ≤ (xs ++ e :: ys).length) : ks[i]? = some k := by
    unfold ks; rw [List.getElem?_replicate,ite_eq_left (by omega)]
  refine ⟨xs.length,xs.length,(xs ++ e :: ys).length,e,e,e,t,z,k,k,k,k,k,
    a0,a1,a2,a3,b0,b1,b2,b3,pa,pb,ret,Nat.le_refl _,lt,len.symm,rfl,rfl,
    ⟨xs.length,by unfold seq; rw [count]; exact lt,entryPrefix r D k initial preSteps run⟩,
    he,atK _ (Nat.le_of_lt lt),el,distinct,al,bl,ent,sealedAt,foot,win,
    fun n _ _ => noBlock r D k p ks n,?_,he,ht,atK _ (Nat.le_of_lt lt),atK _ lt,
    quiet,bodyX,segmentAt r.main k p lt he,.done ⟨rfl,rfl⟩,sys,res,⟨rfl,fun _ => rfl,fun _ _ => rfl⟩,
    ⟨xs.length,occurrence r.main k p he ht⟩,cyc,el,post,rfl,hz,atK _ (Nat.le_refl _),
    writes,returned,value,frame⟩
  intro n lo hi
  exact noStop r k initial p win lo hi ks (fun m a =>
    a.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3 ∧
    CertiFFI.Card.CardFrame r.os.space (SignerFootprint r) (fun _ => False) 0 k (userSide e) m (userSide a))

/-- The generated execution itself supplies the native path, including
raw labels and records, used by the joint witness. -/
theorem jointOfSteps {g : Setup} {a : Input} {r : LaunchRecord}
    {D : DeploymentConstraints r.os} {img : Image} {k s xs u}
    (x : X g a r k s) (el : s.regs.PSTATE.EL = 0#2) (p : Steps s xs u)
    (fixed : BodyAt r img s (edges r.main u xs) (List.replicate (xs.length+1) k))
    (exercise : ∀ v, IndexedView r.os Rat D (r.tidOf r.main) r.main s k (edges r.main u xs)
       (List.replicate (xs.length+1) k) v k u →
       ModelExercise r D img k s (edges r.main u xs) (List.replicate (xs.length+1) k)
         (labels r.main (edges r.main u xs)) k u v) : Joint g a r D img :=
  assemble x (model r D k el p) fixed exercise

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
