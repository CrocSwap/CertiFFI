/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitJoin
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResumeJoin

B1 (l6-prove): `card_v1T`'s `hRes` from its two halves.

* `hUser` (P1, tworun `hRes_user`): the resume target `s'` is at EL0 with `p`'s PC, GPRs and
  `BTYPE` (from the interrupt receipt and the resume law) and the card's image `XView`.
* `hInvK` (sve-byte, `Rebuild`): the body invariant at word `k` carried from `p` to an EL0 state
  `s` with `p`'s PC, GPRs and `BTYPE`, its system half rebuilt from `CardEntryS s` (as `card_init`
  does at word 0, over `start_of_entry`) and its bytes from `XView s`.
* `card_hRes`: they give `hRes`: `s'` continues the line at `p`'s word with `p`'s GPRs; its host
  configuration is `CardEntryS.host`. (`el0_regs_of_userSide`: EL0 states with equal user registers
  have equal PC, GPRs and `BTYPE`.)
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardNoRetryG
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.OS.Standard.V1Join


namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- EL0 states with the same user registers have the same PC, GPRs and `BTYPE`. -/
theorem el0_regs_of_userSide {s s' : State} (h0 : s.regs.PSTATE.EL = 0#2)
    (h0' : s'.regs.PSTATE.EL = 0#2) (h : (userSide s').regs = (userSide s).regs) :
    s'.regs._PC = s.regs._PC ∧ s'.regs.gpr = s.regs.gpr ∧
      s'.regs.PSTATE.BTYPE = s.regs.PSTATE.BTYPE := by
  have hpc := congrArg (fun r => r.pc) h
  have hg := congrArg (fun r => r.gpr) h
  have hb := congrArg (fun r => r.btype) h
  simp only [userSide, OSWitness.Machine.userRegs, IsaWitness.Std.UserView.projRegs, h0, h0']
    at hpc hg hb
  refine ⟨by simpa using hpc, ?_, by simpa using hb⟩
  apply Vector.ext
  intro i hi
  exact congrFun hg ⟨i, hi⟩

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


/-- **B1, `hRes` assembled.** -/
theorem card_hRes {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {tidOf : Nat → Nat} {main : Nat} {F : VA → Prop} (base : BitVec 64)
    (hUser : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) k p t s' k',
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → EntryStep real p t →
      (OSWitness.Linux.linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept (OSWitness.Linux.linuxOS vvar vdso fa) F k (userSide t) k' (userSide s') →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧
        ResidentX base g0.x0 g0.x1 s') →
      s'.regs.PSTATE.EL = 0#2 ∧ s'.regs._PC = p.regs._PC ∧ s'.regs.gpr = p.regs.gpr ∧
        s'.regs.PSTATE.BTYPE = p.regs.PSTATE.BTYPE ∧
        XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s')
    (hInvK : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat), k < 35 →
      ∀ p s : State, Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k p →
      p.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      s.regs.PSTATE.EL = 0#2 → s.regs._PC = p.regs._PC → s.regs.gpr = p.regs.gpr →
      s.regs.PSTATE.BTYPE = p.regs.PSTATE.BTYPE →
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s → CardEntryS base g0.x0 g0.x1 s →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s) :
    ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) k p t s' k',
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → EntryStep real p t →
      (OSWitness.Linux.linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept (OSWitness.Linux.linuxOS vvar vdso fa) F k (userSide t) k' (userSide s') →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧
        ResidentX base g0.x0 g0.x1 s') →
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s' := by
  intro a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR
  obtain ⟨hel', hpc', hg', hbt', hX'⟩ :=
    hUser a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR
  obtain ⟨hS', -⟩ := hR hel'
  obtain ⟨⟨j, hj, hpc, hInv, -⟩, -⟩ := hB
  have hInv' := hInvK a0 a1 a2 a3 b0 b1 b2 b3 g0 j hj p s' hInv hpc hel' hpc' hg' hbt' hX' hS'
  exact ⟨⟨j, hj, hpc'.trans hpc, hInv', hX'⟩, hS'.host⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
