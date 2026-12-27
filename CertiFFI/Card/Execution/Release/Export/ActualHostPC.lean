/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.EntryHostCycle
public import IsaWitness.Release.Export.HostReceipt
public import IsaWitness.Cycle.Export.UserCycleParts
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Host (HostExit hostProgram)
open IsaWitness.Release.Export.Proof.Entry (svcForm)
open IsaWitness
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Forms.Impl IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.ModelIface.Step.Export.UserSvcObserver
public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.User.Entry CertiFFI.Card.Execution.Proof.Entry
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
namespace CertiFFI.Card.Execution.Release.Export.Host
set_option autoImplicit false

private theorem actualHostRun
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Step.UserBti.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {w : BitVec 32} {s : State}
    (canon : ∀ f W, inv f = some W → fullInventory f = some W)
    (svc : Exception.SvcDecode.IsSvcWord w = true)
    {d : DecodedForm inv} (cl : classify inv w = some d)
    (cs : Case d.witness.spec.Fields) (hc : cs ∈ d.witness.spec.cases)
    (hw : ExecW s s) (host : SvcHost s) :
    ∃ t, (cs.prog real d.fields).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      HostExit s.regs._PC t := by
  have eq : fullInstance.data svcForm = some Forms.System.Svc.data := rfl
  have can : fullInventory svcForm =
      some (fullInstance.valid svcForm Forms.System.Svc.data eq).toWitness := by
    unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
    split
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans eq)
      rfl
    · rename_i hd
      rw [eq] at hd
      cases hd
  obtain ⟨hf, he⟩ := decoded_svc can canon svc cl
  clear cl
  obtain ⟨f, W, hi, x⟩ := d
  dsimp only at hf he cs hc ⊢
  subst hf
  obtain rfl := eq_of_heq he
  exact hostProgram (real := real) hw host cs hc x

theorem entryHostPC_actual
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Step.UserBti.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Step.UserSvc.Facts] [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    [RestoreAlg.Facts] [RestoreCompose.Facts] [RestoreComposeMono.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} [facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : ArchFacts.CfgAtControlLocal) (hS4 : s4_fetchInstr_stmt)
    (start : L1CycleStartPremises357S fullInventory inv s c acc) (cfg : CfgScope s)
    (scope : S3RunScope real @LandScopeQ357S inv s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    : EntryHostPC s t := by
  intro host ec hw
  have H := l1CycleStart357S_toS3HypFullG start
  obtain ⟨req, p, u, draw, pending⟩ :
      ∃ req p u, cycleDraws s = .ok req p ∧ TakePendingInterrupts req p = .ok false u := by
    unfold Boundary.cycleSvcWord at hw
    cases h : Exception.SvcDecode.cycleA64Word s with
    | none => rw [h] at hw; exact (hw rfl).elim
    | some w => exact pendingFalse h
  obtain ⟨s2, drawn, s3, b, reset, pre, addr⟩ :=
    facts.s3_partPrefix inv s c acc H req p u draw pending
  have reach : ReachFetch s b drawn := ⟨req, p, u, s2, s3, draw, pending, reset, pre, addr⟩
  obtain ⟨fetch, _⟩ := facts.s3_partFetch inv s c acc H b drawn reach
  rcases fetch with ⟨alt, member, pa, a, g, k, f, _, out, fetched, _⟩ | ⟨_, _, _, bad, _⟩
  case inr =>
    exact (hw (cycleSvcWord_fetch_error start.runState.aarch64 start.runState.hnoReset
      reach bad)).elim
  let w := altWord s c alt pa
  obtain ⟨d, cl⟩ := classify_of_word inv w (H.classified alt member pa a g k out)
    (H.witnessed alt member pa a g k out)
  obtain ⟨x, mid⟩ := facts.s3_partMid inv s c acc H b drawn w f reach fetched
  have atX : ReachExec s f x drawn w := ⟨b, reach, fetched, mid⟩
  obtain ⟨ready, halt, _⟩ := facts.s3_partReadyExec inv s c acc H f x drawn w d atX cl
  obtain ⟨cs, mem, ctx, decode⟩ := s3_decodeExecute_of_classify real inv w d cl x ready halt
  have form : ExecForm real inv w x x d cs := ⟨mem, ctx, .inl ⟨cl, rfl⟩⟩
  have svc := svcWord_of_reachExec start.runState.aarch64 start.runState.hnoReset hw atX
  have user := (facts.reachExec_execInv H atX).1.1
  obtain ⟨z, run, ne, ep, pc⟩ := actualHostRun (real := real) H.invCanon svc cl cs mem user
    (svcHost_of_reachExec hCL hS4 host H atX)
  obtain ⟨v, _, _, finish, _⟩ := s3_partTaken_bound_finalV2 real inv s c acc H cfg
    f x x drawn w d cs atX form (scope f x x drawn w d cs atX form) z run ne
  have de := (decode (by
    intro e y he
    rw [run] at he
    cases he
    rfl)).trans run
  have top : (__TopLevel (real := real) () : SailM Unit) s = .ok () v := by
    refine topLevel_of_body real s H.ready.cfg.debugOff draw pending reset
      (userBody_err real pre ?_ (execHandler_taken drawn z) finish.1)
    dsimp only [w] at mid de
    simp only [bind, EStateM.bind, addr, fetched, mid, de]
  cases hc.symm.trans top
  obtain ⟨eq, _, _, esr⟩ := entryEnd_regs finish ep ne
  rw [esr] at ec
  have pz : (projRegs z).pc = elrAt z.regs := by simp [projRegs, ne]
  have px : (projRegs x).pc = x.regs._PC := by simp [projRegs, user.1.1.user.el0]
  rw [eq, pz, pc ec, ← px, projRegs_of_reachExec hCL hS4 H atX, BitVec.add_sub_cancel]

end CertiFFI.Card.Execution.Release.Export.Host
end
