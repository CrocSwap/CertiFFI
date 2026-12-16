/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.ResumeJoin
public import CertiFFI.Generic.Card.LessThanBit.ResumeUser
public import CertiFFI.Generic.Card.LessThanBit.EnvJoin
public import CertiFFI.Generic.Card.CardFrame
public import OSWitness.Standard.V1CallStep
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
    (x : RealRun) (k0 : (linuxOS vvar vdso fa).K) (ys : List State)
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

open OSWitness.Linux (linuxOS) in
/-- **The citable statement** (a statement def, so the claim's head is a Generic.Card constant;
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
    (F : VA → Prop) (base lb : BitVec 64) (img : IsaWitness.Std.UserView.Abi.Image)
    (sealOff : Nat) (res : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (Fr : (linuxOS vvar vdso fa).K → UserSide → (linuxOS vvar vdso fa).K → UserSide → Prop)
    (Ow : UserSide → UserSide → UserSide → Prop) : Prop :=
  ∀ (x : RealRun), D.Executes x →
    ∃ (k0 : (linuxOS vvar vdso fa).K) (ys : List State) (ks : List (linuxOS vvar vdso fa).K),
      SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧
        CardLtbV1Body I hI inv vvar vdso fa D tidOf main F base lb img sealOff res Fr Ow x k0 ys ks

open OSWitness.Linux (linuxOS) in
/-- **The citable statement with the card frame** (Doug 21:05Z): `CardLtbV1` at
`Fr := CardFrame space F W depth` (content form, Doug 22:30Z) and
`Ow u0 := CardOwnWrites W (entry SP of u0) depth` (low-half VAs). lessThanBit's
instance is `W := ⊥`, `depth := 0` (F4). -/
abbrev CardLtbV1F (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (F : VA → Prop) (base lb : BitVec 64) (img : IsaWitness.Std.UserView.Abi.Image)
    (sealOff : Nat) (res : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (W : VA → Prop) (depth : Nat) : Prop :=
  CardLtbV1 I hI inv vvar vdso fa D tidOf main F base lb img sealOff res
    (CertiFFI.Generic.Card.CardFrame (linuxOS vvar vdso fa).space F W depth)
    (fun u0 => CertiFFI.Generic.Card.CardOwnWrites W (abiView u0).sp depth)

open OSWitness.Linux (linuxOS) in
/-- **The launch premise shape** (Card-visible; D2042): in every admitted run's view, a run whose
launch PC is `entryPC` has launch state satisfying `AtLaunch`. Program specifics (the entry offset,
the image) enter only through `entryPC` and `AtLaunch`; the signer's `SignerLaunched` is this at
`entryPC := r.base + e_entry`, `AtLaunch := ImageAtLaunch r`. -/
def LaunchedAt (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (entryPC : VA) (AtLaunch : (linuxOS vvar vdso fa).K → State → Prop) : Prop :=
  ∀ (x : RealRun), D.Executes x → ∀ k0 ys ks,
    SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks →
    ∀ s0, prevState x main ys 0 = some s0 →
      (OSWitness.Standard.Call.callProj (linuxOS vvar vdso fa) (.running k0 s0)).pc = entryPC →
      AtLaunch k0 s0

open OSWitness.Linux (linuxOS) in
/-- **The launch-bound card statement** (Doug D2042: the headline claim's Card head): for every
admitted run there is a v1 view such that, if the run launches at `entryPC`, its launch state
satisfies `AtLaunch` AND the card statement with its frame (`CardLtbV1Body` at
`CardFrame space F W depth` / `CardOwnWrites W sp0 depth`) holds of the same view. -/
def CardLtbV1Launched (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (F : VA → Prop) (base lb : BitVec 64) (img : IsaWitness.Std.UserView.Abi.Image)
    (sealOff : Nat) (res : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (W : VA → Prop) (depth : Nat)
    (entryPC : VA) (AtLaunch : (linuxOS vvar vdso fa).K → State → Prop) : Prop :=
  ∀ (x : RealRun), D.Executes x →
    ∃ (k0 : (linuxOS vvar vdso fa).K) (ys : List State) (ks : List (linuxOS vvar vdso fa).K),
      SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧
      ∀ s0, prevState x main ys 0 = some s0 →
        (OSWitness.Standard.Call.callProj (linuxOS vvar vdso fa) (.running k0 s0)).pc = entryPC →
        AtLaunch k0 s0 ∧
          CardLtbV1Body I hI inv vvar vdso fa D tidOf main F base lb img sealOff res
            (CertiFFI.Generic.Card.CardFrame (linuxOS vvar vdso fa).space F W depth)
            (fun u0 => CertiFFI.Generic.Card.CardOwnWrites W (abiView u0).sp depth) x k0 ys ks

open OSWitness.Linux (linuxOS) in
include hCL hS4 hP hClean hDraws in
/-- **The lessThanBit card, citable form**: `CardLtbV1` with X0 = the card's `flow` and the trivial
frame and own-writes relations, from `card_v1T` with `card_hRes` and `card_hEnv`. Premise: `TrustV`.
The inventory is `Words.invNoLs64` (the card fetches no LS64 form: `Words.form_noLs64`). Pre-seal
calls are NOT covered (fresh review HIGH-1). With `Fr`, `Ow := True` the frame and own-writes parts
are VACUOUS: this instance is not a frame result (reviewer-2). **NOT CITABLE for any frame claim**
(burn-3 23:00Z); the claim head is `card_v1C'` (`LessThanBitFrame`, `CardLtbV1F … ⊥ 0`). -/
theorem card_v1C {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop} (base lb : BitVec 64) (img : IsaWitness.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64)
    (sealOff : Nat)
    (hTV : TrustV vvar vdso fa real D tidOf main F base lb img sealOff) :
    CardLtbV1 I hI inv vvar vdso fa D tidOf main F base lb img sealOff flow
      (fun _ _ _ _ => True) (fun _ _ _ => True) := by
  intro x hx'
  obtain ⟨k0, ys, ks, hV, h⟩ := card_v1T I hI inv hCL hS4 hP hClean hDraws base lb
    img hfull
    (card_hRes I hI inv base
      (fun a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR =>
        hRes_user I hI inv hS4 base a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR)
      (card_hInvK I hI inv hCL hS4 hP hClean hDraws base hfull))
    (card_hEnv I hI inv hCL hS4 hP hClean hDraws base hfull) (fun _ _ _ _ => True)
    (fun _ _ _ _ _ => trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    sealOff hTV x hx'
  refine ⟨k0, ys, ks, hV, ?_⟩
  intro i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hkE hel0 hU hSeal hFc i hwin hi hnb hns
  obtain ⟨hst, -⟩ := h i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hkE hel0 hU hSeal hFc i
    hwin hi hnb (fun j h1 h2 s k hs hk hst => hns j h1 h2 s k hs hk
      (hst.imp (fun hr => ⟨hr.1, hr.2.1.2, trivial⟩) id))
  refine ⟨fun s k hsi hki => ?_, fun j s s' k k' kp p => ?_⟩
  · rcases hst s k hsi hki with ⟨hq, hB⟩ | ⟨hpc, hF⟩ | hel
    · exact .inl ⟨hq, hB⟩
    · exact .inr (.inl ⟨hpc, hF.1.2, trivial⟩)
    · exact .inr (.inr hel)
  · exact fun _ _ _ _ _ _ _ _ _ _ _ => trivial

end CertiFFI.Generic.Card.LessThanBit
