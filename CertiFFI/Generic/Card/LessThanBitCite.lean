/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.ResumeJoin
public import CertiFFI.Generic.Card.LessThanBit.ResumeUser
public import CertiFFI.Generic.Card.LessThanBit.EnvJoin
/-!
# CertiFFI.Generic.Card.LessThanBitCite

The citable lessThanBit card at the v1 Linux deployment (l6-prove): `card_v1T` with its two open
inputs discharged, `hRes` by `card_hRes` (user half: tworun `hRes_user`; body invariant carried:
sve-byte `card_hInvK`) and `hEnv` by sve-byte `card_hEnv`. Its only premise is the deployment
premise `TrustV` (plus the model facts every card takes: `hCL hS4 hP hClean hDraws`).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Release.Export.SvebM1b
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardNoRetry
open IsaWitness.Release.Export.CardNoRetryG
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open OSWitness.Standard.V1Join


namespace CertiFFI.Generic.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option autoImplicit false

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

open OSWitness.Linux (linuxOS) in
include hCL hS4 hP hClean hDraws in
/-- **The lessThanBit card, citable form** (`card_v1T`'s conclusion). For every execution of the v1
Linux deployment there is a v1 sequential view (`TrustV`'s; a `SeqViewV1` view) in which, at every
card entry (an EL0 view state whose user side, the run's, satisfies `CardEntryU`, with the card's
bytes in `F`), the line holds (`LinuxQuiet ∧ BodyXV`) or has returned or left EL0 at every boundary
of the card window reached before the first block and the first stop. Premise: `TrustV`.
TEMPORARY input `hBT` (tworun, the `BTYPE` half of `hRes_user`: `SPSR[11:10]` at the entry). -/
theorem card_v1C {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop} (base lb : BitVec 64) (img : IsaWitness.Std.UserView.Abi.Image)
    (hfull : inv = IsaWitness.Release.Export.L6Retry.fullInventory)
    (hBT : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) k p t s' k',
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → EntryStep real p t →
      (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s') →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧
        ResidentX base g0.x0 g0.x1 s') →
      s'.regs.PSTATE.BTYPE = p.regs.PSTATE.BTYPE)
    (hTV : TrustV vvar vdso fa real D tidOf main F base lb img)
    (x : RealRun) (hx' : D.Executes x) :
    ∃ (k0 : (linuxOS vvar vdso fa).K) (ys : List State) (ks : List (linuxOS vvar vdso fa).K),
      LaunchK (linuxOS vvar vdso fa) tidOf main x k0 ∧
        ys.map userSide = (x.states main).map userSide ∧
      ks.length = ys.length + 1 ∧ ks[0]? = some k0 ∧
      ∀ (i0 : Nat) (s0 : State) (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : BitVec 64),
        prevState x main ys i0 = some s0 → s0.regs.PSTATE.EL = 0#2 →
        CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s0) →
        (∀ va, InFc base pa pb va → F va) →
      ∀ i, InWindow x main ys i0 ret i → i ≤ ys.length →
        (∀ j, i0 ≤ j → j < i →
          NoBlockAt (linuxOS vvar vdso fa) real D (tidOf main) x main ys ks j) →
        (∀ j, i0 ≤ j → j < i → NoStopAt (fun _ s => (s.regs._PC = ret ∧
          Final a0 a1 a2 a3 b0 b1 b2 b3 (track s0.regs.gpr) s) ∨ s.regs.PSTATE.EL ≠ 0#2)
          x main ys ks j) →
        ∀ s k, prevState x main ys i = some s → ks[i]? = some k →
          (LinuxQuiet (tidOf main) F k (userSide s) ∧
            BodyXV I hI inv (XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
              base (track s0.regs.gpr) s) ∨
          ((s.regs._PC = ret ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 (track s0.regs.gpr) s) ∨
            s.regs.PSTATE.EL ≠ 0#2) :=
  card_v1T I hI inv hCL hS4 hP hClean hDraws base lb img hfull
    (card_hRes I hI inv base
      (fun a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR =>
        have h := hRes_user I hI inv hS4 base a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv
          hFc hR
        ⟨h.1, h.2.1, h.2.2.1, hBT a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR,
          h.2.2.2⟩)
      (card_hInvK I hI inv hCL hS4 hP hClean hDraws base hfull))
    (card_hEnv I hI inv hCL hS4 hP hClean hDraws base hfull) hTV x hx'

end CertiFFI.Generic.Card.LessThanBit
