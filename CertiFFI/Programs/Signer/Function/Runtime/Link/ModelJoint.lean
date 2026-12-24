/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Card
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
open OSWitness.Standard.SealStep LinkConsumers
set_option autoImplicit false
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

/-- The generated component obligation is entirely about the chosen path. -/
@[expose] def ModelExercise (r : LaunchRecord) (D : DeploymentConstraints r.os) (img : Image)
    (k₀ : LinuxK) (s₀ : State) (seq : List RunStep) (ks : List LinuxK) (os : List (Option CycleObs))
    (kf : LinuxK) (sf : State) (v : List LinuxK) : Prop :=
  let run := runOf r.vvar r.vdso r.fa r.main s₀ seq kf
  let ys := threadStates seq r.main
  let base := addr r Facts.lessThanBitOff
  let F := SignerFootprint r
  let frame := CertiFFI.Card.CardFrame r.os.space F (fun _ => False) 0
  ∃ (i j t : Nat) (e s p u z : State) (ke k kp l kz : LinuxK)
    (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : VA),
    i ≤ j ∧ j < t ∧ t = ys.length ∧ z = sf ∧ kz = kf ∧
    (∃ n, n < seq.length ∧ ownIdx r.main seq n = i ∧
      Path r.vvar r.vdso r.fa Rat D r.tidOf r.main k₀ s₀ (seq.take n) (ks.take (n+1))
        (os.take n) ke e) ∧
    sufPrev r.main s₀ seq i = some e ∧ v[i]? = some ke ∧
    e.regs.PSTATE.EL = 0#2 ∧ pa ≠ pb ∧ pa.toNat % 8 = 0 ∧ pb.toNat % 8 = 0 ∧
    CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret r.base img (userSide e) ∧
    Sealed r.base Facts.sealOff (userSide e) ∧ (∀ x, InFc base pa pb x → F x) ∧
    InWindowS r.main s₀ seq i ret t ∧
    (∀ n, i ≤ n → n < t → NoBlockAt r.os Rat D (r.tidOf r.main) run r.main ys v n) ∧
    (∀ n, i ≤ n → n < t → NoStopAt (O := r.os) (fun m w =>
      (w.regs._PC = ret ∧ w.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3 ∧
        frame ke (userSide e) m (userSide w)) ∨ w.regs.PSTATE.EL ≠ 0#2) run r.main ys v n) ∧
    sufPrev r.main s₀ seq j = some s ∧ ys[j]? = some u ∧
    v[j]? = some k ∧ v[j+1]? = some l ∧
    LinuxQuiet (r.tidOf r.main) F k (userSide s) ∧
    BodyXV I0 hI0 (real := Rat) Words.invNoLs64 (XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3)
      a0 a1 a2 a3 b0 b1 b2 b3 base (track e.regs.gpr) s ∧
    SegEnds r.main s₀ seq ks j k s kp p ∧
    EnvChain r.os D (r.tidOf r.main) k s kp p ∧
    CardEntryS base pa pb p ∧ ResidentX base pa pb p ∧
    ViewKept r.os F k (userSide s) kp (userSide p) ∧
    (∃ n st c, seq[n]? = some st ∧ st.n = r.main ∧ st.env = false ∧
      st.kind = .cycle ∧ ownIdx r.main seq n = j ∧ st.pre = p ∧ st.post = u ∧
      ks[n]? = some kp ∧ ks[n+1]? = some l ∧
      (os[n]?).join = some c ∧ (cycles seq (fun i => (os[i]?).join))[cycleIdx seq n]? = some c) ∧
    SailCycleV42 Rat p u ∧ p.regs.PSTATE.EL = 0#2 ∧ u.regs.PSTATE.EL = 0#2 ∧ l = kp ∧
    sufPrev r.main s₀ seq t = some z ∧ v[t]? = some kz ∧
    CertiFFI.Card.CardOwnWrites (fun _ => False) (CertiFFI.Card.OS.Standard.abiView (userSide e)).sp 0
      (userSide p) (userSide u) ∧
    CardReturned ret z ∧ z.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3 ∧
    frame ke (userSide e) kz (userSide z)


/-- The same open body obligation as in PathInvariant, specialized to one raw sequence. -/
@[expose] def BodyAt (r : LaunchRecord) (img : Image) (s : State)
    (seq : List RunStep) (ks : List LinuxK) : Prop :=
  TrustBodyRun r.vvar r.vdso r.fa r.tidOf r.main (SignerFootprint r)
    (addr r Facts.lessThanBitOff) r.base img Facts.sealOff s seq ks

/-- All variables of the generated instance are fixed before choosing the model path. -/
@[expose] def Joint (g : Setup) (a : Input) (r : LaunchRecord)
    (D : DeploymentConstraints r.os) (img : Image) : Prop :=
  ∃ k s seq ks os kf sf, X g a r k s ∧
    Path r.vvar r.vdso r.fa Rat D r.tidOf r.main k s seq ks os kf sf ∧
    BodyAt r img s seq ks ∧
    (∀ v, IndexedView r.os Rat D (r.tidOf r.main) r.main s k seq ks v kf sf →
       ModelExercise r D img k s seq ks os kf sf v) ∧
    ∃ v, IndexedView r.os Rat D (r.tidOf r.main) r.main s k seq ks v kf sf ∧
      ModelExercise r D img k s seq ks os kf sf v ∧
      CardLtbV1Body I0 hI0 Words.invNoLs64 r.vvar r.vdso r.fa D r.tidOf r.main
        (SignerFootprint r) (addr r Facts.lessThanBitOff) r.base img Facts.sealOff flow
        (CertiFFI.Card.CardFrame r.os.space (SignerFootprint r) (fun _ => False) 0)
        (fun u => CertiFFI.Card.CardOwnWrites (fun _ => False) (CertiFFI.Card.OS.Standard.abiView u).sp 0)
        (runOf r.vvar r.vdso r.fa r.main s seq kf) k (threadStates seq r.main) v
theorem assemble {g : Setup} {a : Input} {r : LaunchRecord} {D : DeploymentConstraints r.os}
    {img : Image} {k s seq ks os kf sf} (x : X g a r k s)
    (path : Path r.vvar r.vdso r.fa Rat D r.tidOf r.main k s seq ks os kf sf)
    (fixed : BodyAt r img s seq ks)
    (exercise : ∀ v, IndexedView r.os Rat D (r.tidOf r.main) r.main s k seq ks v kf sf →
       ModelExercise r D img k s seq ks os kf sf v) : Joint g a r D img := by
  obtain ⟨len,first,last,finish,b⟩ := modelView (r := r) path
  obtain ⟨v,l,t,view⟩ := b.toView len first
  have hk := Option.some.inj (view.tail.1.symm.trans last)
  have ht := Option.some.inj (view.tail.2.1.symm.trans finish)
  rw [hk,ht] at view
  have body := window (r := r) first view fixed
  exact ⟨k,s,seq,ks,os,kf,sf,x,path,fixed,exercise,v,view,exercise v view,
    CertiFFI.Programs.Signer.Function.Card.LessThanBitClose.card_viewFrame_closed (vvar := r.vvar) (vdso := r.vdso) (fa := r.fa)
    (D := D) (tidOf := r.tidOf) (main := r.main) (F := SignerFootprint r)
    (addr r Facts.lessThanBitOff) r.base img Facts.sealOff (fun _ h => h.1) _ k _ v view.length body⟩

end CertiFFI.Programs.Signer.Runtime.Seal.Paths
end
