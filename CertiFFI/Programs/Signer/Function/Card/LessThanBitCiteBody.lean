/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVBody
public import OSWitness.Standard.V1JoinDefs

open OSWitness.Standard.V1Join (NoBlockAt NoStopAt)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv CertiFFI.Card.Rules.Release.Export.SvebM1b OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Standard.V1Join
open OSWitness.Linux (linuxOS)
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

/-- The per-view body of `CardLtbV1`: for the view `(k0, ys, ks)` of run `x`, the per-entry,
per-boundary statement (see `CardLtbV1`). -/
def CardLtbV1Body (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (F : VA → Prop) (base lb : BitVec 64) (img : IsaWitness.Std.UserView.Abi.Image)
    (sealOff : Nat) (res : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (Fr : (linuxOS vvar vdso fa).K → UserSide → (linuxOS vvar vdso fa).K → UserSide → Prop)
    (Ow : UserSide → UserSide → UserSide → Prop)
    (x : RealRun) (_k0 : (linuxOS vvar vdso fa).K) (ys : List State)
    (ks : List (linuxOS vvar vdso fa).K) : Prop :=
  ∀ (i0 : Nat) (s0 : State) (kE : (linuxOS vvar vdso fa).K)
    (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : BitVec 64),
    prevState x main ys i0 = some s0 → ks[i0]? = some kE → s0.regs.PSTATE.EL = 0#2 →
    CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s0) →
    Sealed lb sealOff (userSide s0) →
    (∀ va, InFc base pa pb va → F va) →
  ∀ i, InWindow x main ys i0 ret i → i ≤ ys.length →
    (∀ j, i0 ≤ j → j < i →
      NoBlockAt (linuxOS vvar vdso fa) real D (tidOf main) x main ys ks j) →
    (∀ j, i0 ≤ j → j < i → NoStopAt (fun k s => (s.regs._PC = ret ∧
      s.regs.gpr[0] = res a0 a1 a2 a3 b0 b1 b2 b3 ∧ Fr kE (userSide s0) k (userSide s)) ∨
      s.regs.PSTATE.EL ≠ 0#2) x main ys ks j) →
    (∀ s k, prevState x main ys i = some s → ks[i]? = some k →
      (LinuxQuiet (tidOf main) F k (userSide s) ∧
        BodyXV I hI inv (XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
          base (track s0.regs.gpr) s) ∨
      ((s.regs._PC = ret ∧ s.regs.gpr[0] = res a0 a1 a2 a3 b0 b1 b2 b3 ∧
        Fr kE (userSide s0) k (userSide s)) ∨ s.regs.PSTATE.EL ≠ 0#2)) ∧
    (∀ j s s' k k' kp p, i0 ≤ j → j < i → prevState x main ys j = some s →
      ys[j]? = some s' → ks[j]? = some k → ks[j + 1]? = some k' →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s kp p →
      (p.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb p ∧ ResidentX base pa pb p ∧
        ViewKept (linuxOS vvar vdso fa) F k (userSide s) kp (userSide p)) →
      SailCycleV42 real p s' → p.regs.PSTATE.EL = 0#2 → s'.regs.PSTATE.EL = 0#2 →
      Ow (userSide s0) (userSide p) (userSide s'))

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
