module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitJoin
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvJoin (B2/B1, sve-b): `card_v1T`'s `hEnv` and `card_hRes`'s
`hInvK`, discharged

`card_hEnv` proves `card_v1T`'s `hEnv` exactly as stated there: an environment chain keeps
the line, from `TrustV`'s `OwnStepW` endpoint clause. The register part rides on
`EnvChain`'s register equality (`envChain_regs`, `card_envInv` over `SvebEnvRebuild`); the
endpoint's bytes come from `x_of_viewKept`, its walk and system facts from `CardEntryS`.
-/
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardNoRetryG
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.OS.Standard.V1Join
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- An environment chain keeps the registers (`SameRM` at each link, `q'.regs = q.regs`). -/
theorem envChain_regs {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid} {k k' : O.K}
    {s p : State} (h : EnvChain O D tid k s k' p) : IsaWitness.Release.Export.SvebEnvRebuild.SamePend s.regs p.regs := by
  induction h with
  | done h => exact .of_eq h.1.symm
  | env h1 _ hq _ _ ih => exact (IsaWitness.Release.Export.SvebEnvRebuild.SamePend.of_eq (hq.trans h1.1.symm)).trans ih
  | arrive h1 ha _ ih =>
    obtain ⟨i, rfl⟩ := ha
    exact ((IsaWitness.Release.Export.SvebEnvRebuild.SamePend.of_eq h1.1.symm).trans ⟨some i, rfl⟩).trans ih

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)


section EnvJoin
open OSWitness.Linux (linuxOS)

include hCL hS4 hP hClean hDraws in
/-- The instruction invariant crosses an environment segment using register
equality and the endpoint bytes. Linux quietness is handled separately. -/
theorem card_body_env {O : OSContract} {F : VA → Prop} {k kp : O.K} {s p : State}
    (base : BitVec 64) (hfull : inv = Words.invNoLs64)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs)
    (body : BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3)
      a0 a1 a2 a3 b0 b1 b2 b3 base g0 s)
    (hreg : IsaWitness.Release.Export.SvebEnvRebuild.SamePend s.regs p.regs)
    (hFc : ∀ va, InFc base g0.x0 g0.x1 va → F va)
    (hV : ViewKept O F k (userSide s) kp (userSide p))
    (hR : ResidentX base g0.x0 g0.x1 p)
    (hS : CardEntryS base g0.x0 g0.x1 p) :
    BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3)
      a0 a1 a2 a3 b0 b1 b2 b3 base g0 p := by
  obtain ⟨⟨j, hj, hpc, hI', hX⟩, -⟩ := body
  obtain ⟨hC, -, hA, hB, hpa, hpb, -, hbase⟩ := hX
  have hCs : CodeImage base s := fun j hj => by
    simpa only [IsaWitness.Release.Export.CodeFetchView.CodeAtPC,
      IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,
      IsaWitness.Release.Export.SeeResetView.el0FetchPA?_seeReset] using hC j hj
  have hDs : DataImage g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s := fun i hi => by
    exact ⟨(IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset s _).symm.trans
      (hA i hi).1,
      (IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset s _).symm.trans (hB i hi).1⟩
  obtain ⟨hCp, hDp⟩ := x_of_viewKept base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 hFc hV hCs hDs hR
  have hrdA : ∀ i, i < 32 → Translate.el0ReadByte? (seeReset p)
      (g0.x0 + 8 + BitVec.ofNat 64 i) = some (limbByte a0 a1 a2 a3 i) := fun i hi => by
    rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]; exact (hDp i hi).1
  have hrdB : ∀ i, i < 32 → Translate.el0ReadByte? (seeReset p)
      (g0.x1 + 8 + BitVec.ofNat 64 i) = some (limbByte b0 b1 b2 b3 i) := fun i hi => by
    rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]; exact (hDp i hi).2
  have hXp : XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 p :=
    ⟨fun j hj => CertiFFI.Card.Rules.Release.Export.SeeResetView.codeAtPC_seeReset (hCp j hj), hS.rdd,
      fun i hi => ⟨hrdA i hi, hS.leafA i hi (by rw [hrdA i hi]; rfl)⟩,
      fun i hi => ⟨hrdB i hi, hS.leafB i hi (by rw [hrdB i hi]; rfl)⟩,
      hpa, hpb, hS.walks, hbase⟩
  have hinv : ∀ f, f ∉ ls64Forms → (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome →
      (inv f).isSome := by
    subst hfull; exact Words.invNoLs64_of_full
  refine ⟨⟨j, hj, by obtain ⟨_, h⟩ := hreg; rw [h]; exact hpc, ?_, hXp⟩, hS.host⟩
  exact card_envInv I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 base g0 hinv j hj
    s p hI' hpc hreg hXp hS.os.dataBacked hS.cfg0

include hCL hS4 hP hClean hDraws in
/-- **B2, `hEnv` of `card_v1T`, discharged.** An environment chain from a line state
(`LinuxQuiet ∧ BodyXV`) keeps the line, given `TrustV`'s `OwnStepW` clause at the EL0 endpoint
(`CardEntryS`, `ResidentX`, the view kept on `F ⊇ Fc`, `LinuxQuiet`). The endpoint is EL0 (the
chain keeps the registers), its code and data bytes come from `x_of_viewKept`, its walk and system
facts from `CardEntryS`, and the body invariant at the same index from `card_envInv`. -/
theorem card_hEnv {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop} (base : BitVec 64)
    (hfull : inv = Words.invNoLs64) :
    ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) {k s kp p},
      LinuxQuiet (tidOf main) F k (userSide s) ∧
        BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s kp p →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (p.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 p ∧ ResidentX base g0.x0 g0.x1 p ∧
        ViewKept (linuxOS vvar vdso fa) F k (userSide s) kp (userSide p) ∧
        LinuxQuiet (tidOf main) F kp (userSide p)) →
      LinuxQuiet (tidOf main) F kp (userSide p) ∧
        BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p := by
  rintro a0 a1 a2 a3 b0 b1 b2 b3 g0 k s kp p ⟨-, body⟩ hc hFc hW
  have hreg := envChain_regs hc
  have hel : p.regs.PSTATE.EL = 0#2 := by
    obtain ⟨⟨_, _, _, hI', _⟩, _⟩ := body
    obtain ⟨-, -, -, -, -, -, -, hel, -⟩ := hI'.2
    obtain ⟨_, h⟩ := hreg
    rw [h]
    exact hel
  obtain ⟨hS, hR, hV, hQ⟩ := hW hel
  exact ⟨hQ, card_body_env I hI inv hCL hS4 hP hClean hDraws base hfull
    a0 a1 a2 a3 b0 b1 b2 b3 g0 body hreg hFc hV hR hS⟩

include hCL hS4 hP hClean hDraws in
/-- **B1, `hInvK` of `card_hRes`, discharged.** The body invariant at word `k` carried from `p`
to an EL0 state `s` with `p`'s PC, GPRs and `BTYPE`, its system half from `CardEntryS s` and
its bytes from `XView s` (`card_resumeInv`; no LS64: `inv = invNoLs64`). -/
theorem card_hInvK (base : BitVec 64)
    (hfull : inv = Words.invNoLs64) :
    ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat), k < 35 →
      ∀ p s : State, Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k p →
      p.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      s.regs.PSTATE.EL = 0#2 → s.regs._PC = p.regs._PC → s.regs.gpr = p.regs.gpr →
      s.regs.PSTATE.BTYPE = p.regs.PSTATE.BTYPE →
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s → CardEntryS base g0.x0 g0.x1 s →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s := by
  intro a0 a1 a2 a3 b0 b1 b2 b3 g0 k hk p s hI' hpc _ hpcs hgpr hbt hXs hS
  have hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
      IsaWitness.Release.Export.FormInventory.fullInventory f = some w := by
    subst hfull; exact Words.invNoLs64_sub
  have hinv : ∀ f, f ∉ ls64Forms → (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome →
      (inv f).isSome := by
    subst hfull; exact Words.invNoLs64_of_full
  have hls : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none :=
    fun _ f hf => by subst hfull; exact Words.invNoLs64_ls64 f hf
  exact card_resumeInv I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 base g0 hcanon
    hinv k hk p s hI' hpc hpcs hgpr hbt hXs hS.chip hS.os hS.run hS.cfgScope hS.emu hS.user hls
    hS.cfg0 hS.btypeNext

end EnvJoin

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
