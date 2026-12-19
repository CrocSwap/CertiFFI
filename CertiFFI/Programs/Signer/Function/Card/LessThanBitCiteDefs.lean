/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitCiteBody
public import CertiFFI.Card.CardFrame

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv CertiFFI.Card.Rules.Release.Export.SvebM1b OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy CertiFFI.Card.OS.Standard.V1Join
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

/-- **The citable statement** (a statement def, so the claim's head is a signer card constant;
sve-c's C-claim). Parameters fixed per card instance:
* `res`: the value X0 holds at return (`flow` here; the spec's `lessThanBit a b` in `card_v1S`);
* `Fr kE u0 k u`: the frame at RETURN `(k, u)` from the entry's kernel record `kE = ks[i0]` and
  user side `u0` (`CardFrame space F W depth`, Doug 21:05Z rev 2 + 22:30Z content form);
* `Ow u0 u u'`: what one OWN card cycle from `u` to `u'` may write (`CardOwnWrites W sp0 depth`
  with `sp0` the entry SP; low-half VAs, Doug 22:30Z).
For every execution of the v1 Linux deployment there is a v1 sequential view in which, at every
POST-SEAL card entry (an EL0 view state whose user side, the run's, satisfies `CardEntryU` and
`Sealed`, with the card's bytes in `F`), and every boundary `i` of the card window reached before
the first block and the first stop:
* the state at `i` is inside the card (`LinuxQuiet ∧ BodyXV`), or returned (`PC = ret ∧ X0 = res ∧
  Fr`), or not at EL0;
* for every own step before `i` and EVERY env chain `k, s ⇝ kp, p` of it meeting `TrustV`'s
  endpoint condition (`CardEntryS ∧ ResidentX ∧ ViewKept` at an EL0 `p`; Doug 22:40Z), when
  `p → s'` is an EL0 Sail cycle its writes satisfy `Ow`: under TrustV's endpoint conditions, every
  own card cycle writes only `W` ∪ scratch (universal over such chains: an empty chain `p := s`
  can't dodge it, reviewer-2; TrustV's own witness chain is one of them) (the card's own
  writes; env writes are constrained on `F` only, by `TrustV`'s
  `ViewKept`). -/
def CardLtbV1 (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (F : VA → Prop) (base lb : BitVec 64) (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image)
    (sealOff : Nat) (res : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (Fr : (linuxOS vvar vdso fa).K → UserSide → (linuxOS vvar vdso fa).K → UserSide → Prop)
    (Ow : UserSide → UserSide → UserSide → Prop) : Prop :=
  ∀ (x : RealRun), D.Executes x →
    ∃ (k0 : (linuxOS vvar vdso fa).K) (ys : List State) (ks : List (linuxOS vvar vdso fa).K),
      SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧
        CardLtbV1Body I hI inv vvar vdso fa D tidOf main F base lb img sealOff res Fr Ow x k0 ys ks

/-- **The citable statement with the card frame** (Doug 21:05Z): `CardLtbV1` at
`Fr := CardFrame space F W depth` (content form, Doug 22:30Z) and
`Ow u0 := CardOwnWrites W (entry SP of u0) depth` (low-half VAs). lessThanBit's
instance is `W := ⊥`, `depth := 0` (F4). -/
abbrev CardLtbV1F (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (F : VA → Prop) (base lb : BitVec 64) (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image)
    (sealOff : Nat) (res : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (W : VA → Prop) (depth : Nat) : Prop :=
  CardLtbV1 I hI inv vvar vdso fa D tidOf main F base lb img sealOff res
    (CertiFFI.Card.CardFrame (linuxOS vvar vdso fa).space F W depth)
    (fun u0 => CertiFFI.Card.CardOwnWrites W (CertiFFI.Card.OS.Standard.abiView u0).sp depth)

/-- **The launch-bound card statement** (Doug D2042: the headline claim's Card head): for every
admitted run there is a v1 view such that, if the run launches at `entryPC`, its launch state
satisfies `AtLaunch`, AND the card statement with its frame (`CardLtbV1Body` at
`CardFrame space F W depth` / `CardOwnWrites W sp0 depth`) holds of the same view (Doug D2118: pin
and body are siblings on the one view, strictly stronger than the body under the pin). CONDITIONAL:
its non-vacuity witness at a fixed `D` is pending (surge's OSW v1Deploy fixes; reviewer-2 D2049). -/
def CardLtbV1Launched (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (F : VA → Prop) (base lb : BitVec 64) (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image)
    (sealOff : Nat) (res : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (W : VA → Prop) (depth : Nat)
    (entryPC : VA) (AtLaunch : (linuxOS vvar vdso fa).K → State → Prop) : Prop :=
  ∀ (x : RealRun), D.Executes x →
    ∃ (k0 : (linuxOS vvar vdso fa).K) (ys : List State) (ks : List (linuxOS vvar vdso fa).K),
      SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧
      (∀ s0, prevState x main ys 0 = some s0 →
        (CertiFFI.Card.OS.Standard.Call.callProj (linuxOS vvar vdso fa) (.running k0 s0)).pc = entryPC →
        AtLaunch k0 s0) ∧
      CardLtbV1Body I hI inv vvar vdso fa D tidOf main F base lb img sealOff res
        (CertiFFI.Card.CardFrame (linuxOS vvar vdso fa).space F W depth)
        (fun u0 => CertiFFI.Card.CardOwnWrites W (CertiFFI.Card.OS.Standard.abiView u0).sp depth) x k0 ys ks

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
