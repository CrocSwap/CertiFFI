/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Consumers
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.LinkConsumers
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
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

/-- The open component exercise on a supplied projected view. No witness is
provided by the structural link. The caller must fix img and the deployment. -/
@[expose] def Exercise (r : LaunchRecord) (D : DeploymentConstraints r.os) (img : Image)
    (b : Receipt) (v : List LinuxK) : Prop :=
  let ys := threadStates b.history.seq r.main
  let base := addr r Facts.lessThanBitOff
  let F := SignerFootprint r
  let frame := CertiFFI.Card.CardFrame r.os.space F (fun _ => False) 0
  ∃ (i j t : Nat) (e s p u z : State) (ke k kp l kz : LinuxK)
    (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : VA),
    i ≤ j ∧ j < t ∧ t ≤ ys.length ∧
    sufPrev r.main b.start b.history.seq i = some e ∧ v[i]? = some ke ∧
    e.regs.PSTATE.EL = 0#2 ∧ pa ≠ pb ∧ pa.toNat % 8 = 0 ∧ pb.toNat % 8 = 0 ∧
    CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret r.base img (userSide e) ∧
    Sealed r.base Facts.sealOff (userSide e) ∧ (∀ x, InFc base pa pb x → F x) ∧
    InWindowS r.main b.start b.history.seq i ret t ∧
    (∀ n, i ≤ n → n < t → NoBlockAt r.os Rat D (r.tidOf r.main) b.run r.main ys v n) ∧
    (∀ n, i ≤ n → n < t → NoStopAt (O := r.os) (fun m w =>
      (w.regs._PC = ret ∧ w.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3 ∧
        frame ke (userSide e) m (userSide w)) ∨ w.regs.PSTATE.EL ≠ 0#2) b.run r.main ys v n) ∧
    sufPrev r.main b.start b.history.seq j = some s ∧ ys[j]? = some u ∧
    v[j]? = some k ∧ v[j+1]? = some l ∧
    LinuxQuiet (r.tidOf r.main) F k (userSide s) ∧
    BodyXV I0 hI0 (real := Rat) Words.invNoLs64 (XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3)
      a0 a1 a2 a3 b0 b1 b2 b3 base (track e.regs.gpr) s ∧
    SegEnds r.main b.start b.history.seq b.history.ks j k s kp p ∧
    EnvChain r.os D (r.tidOf r.main) k s kp p ∧
    CardEntryS base pa pb p ∧ ResidentX base pa pb p ∧
    ViewKept r.os F k (userSide s) kp (userSide p) ∧
    (∃ n st c, b.history.seq[n]? = some st ∧ st.n = r.main ∧ st.env = false ∧
      st.kind = .cycle ∧ ownIdx r.main b.history.seq n = j ∧ st.pre = p ∧ st.post = u ∧
      b.history.ks[n]? = some kp ∧ b.history.ks[n+1]? = some l ∧
      b.labels n = some c ∧ sealObs b (cycleIdx b.history.seq n) = some c) ∧
    SailCycleV42 Rat p u ∧ p.regs.PSTATE.EL = 0#2 ∧ u.regs.PSTATE.EL = 0#2 ∧ l = kp ∧
    sufPrev r.main b.start b.history.seq t = some z ∧ v[t]? = some kz ∧
    CertiFFI.Card.CardOwnWrites (fun _ => False) (CertiFFI.Card.OS.Standard.abiView (userSide e)).sp 0
      (userSide p) (userSide u) ∧
    CardReturned ret z ∧ z.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3 ∧
    frame ke (userSide e) kz (userSide z)

/-- A consumer fit check. The generated history and exercise for every linked view must
be supplied independently. The link gives alignment and the raw action facts
on this receipt, without choosing a second view or proving an exercise. -/
theorem joint {g : Setup} {a : Input} {r : LaunchRecord}
    {D : DeploymentConstraints r.os} {S : Seal.Source} {rp : Receipt → Nat → Prop}
    {C : ChipMemConfig} {ttw : List ConcurrencyInterfaceV1.Event → Prop}
    {F : DeploymentFamily} (scope : Scope g a r D S F)
    (link : SealLink r.vvar r.vdso r.fa Rat D r.tidOf r.main [SignerV1Filter.v2Prog]
      (obsOf S rp) (X g a r) C ttw)
    (inp : LinkInputs r.vvar r.vdso r.fa Rat D r.tidOf r.main [SignerV1Filter.v2Prog]
      (obsOf S rp) (X g a r) C ttw)
    (img : Image) (generated : Receipt → Prop)
    (w : ∃ b, generated b ∧ S.actual b ∧ ∀ v kf sf,
      IndexedView r.os Rat D (r.tidOf r.main) r.main b.start b.kernel
        b.history.seq b.history.ks v kf sf →
      b.history.ks.getLast? = some kf →
      EndpointF r.os Rat S.termFP (r.tidOf r.main) kf sf b.run b.ending → Exercise r D img b v) :
    ∃ b v kf sf, generated b ∧ F.histories g a r b ∧ D.Executes b.run ∧ X g a r b.kernel b.start ∧
      Aligned b.history.seq b.labels ∧ SingleThread r.main b.run ∧
      SCRun Rat (S.atomicOK b) b.start.mem b.history.seq ∧
      SeqRunK r.os Rat D r.tidOf r.main b.run b.kernel b.history.seq b.history.ks ∧
      IndexedView r.os Rat D (r.tidOf r.main) r.main b.start b.kernel
        b.history.seq b.history.ks v kf sf ∧
      b.history.ks.getLast? = some kf ∧
      EndpointF r.os Rat S.termFP (r.tidOf r.main) kf sf b.run b.ending ∧ Exercise r D img b v := by
  obtain ⟨b,gen,hb,exercise⟩ := w
  have f := link inp b hb
  obtain ⟨v,kf,sf,hv,hl,ep⟩ := f.view
  exact ⟨b,v,kf,sf,gen,(scope.2.1 b).mp hb,(inp.covers b.run).mpr ⟨b,hb,rfl⟩,
    inp.atSeal b hb,f.aligned,f.single,(inp.exec b hb).1.sc,f.run,hv,hl,ep,exercise v kf sf hv hl ep⟩

end CertiFFI.Programs.Signer.Runtime.Seal.LinkConsumers
end
