/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBitJoin
public import CertiFFI.Generic.Deploy.ContractClaims
/-!
# CertiFFI.Generic.Card.LessThanBitJoinNC

Contract phase C3: `card_v1TNC`, the lessThanBit card from the NON-CALL `TrustV` body
(`TrustVBodyNC`, Doug D2, guard (A)), by `card_v1T`'s proof with the guard discharged by the card
inside its own window. The five small `private` helpers of `LessThanBitJoin` it uses are copied
here (private, same statements and proofs) so the cited module is unchanged.
-/
public section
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

/-- Body states are at EL0 (`Ready`'s `el0`, read through `seeReset`). -/
private theorem el0_of_bodyXV (X : State → Prop) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (base : BitVec 64) (g0 : Rs) (p : State)
    (h : BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p) :
    p.regs.PSTATE.EL = 0#2 := by
  obtain ⟨⟨k, hk, -, hInv, -⟩, -⟩ := h
  obtain ⟨c0, acc0, H, -⟩ := hInv.2
  exact H.ready.el0


section EntryQuiet
open OSWitness.Linux (linuxOS)
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.S3RebuildCfg

/-- **`hHostCyc`, proved** (Route A). A body cycle keeps the host configuration: the rebuild frame
(`next_agree`, from the cycle's `Start` and the word's `hav`) keeps every translation-control
location, so `HCR_EL2` and `SCR_EL3` are unchanged and, `cfgAt` being defined at the start (the
Ready fetch), so is the EL0 regime (`regime_of_tc`). -/
private theorem hostCfg_cycle (X : State → Prop) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (base : BitVec 64)
    (g0 : Rs)
    (hav35 : ∀ k : Nat, k < 35 → FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (words k)) :
    ∀ p s', BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → UserCycle real inv p s' →
      BodyX I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s' → HostCfg (seeReset s') := by
  rintro p s' ⟨⟨k, hk, -, hInv, -⟩, hh, htge, hirq⟩ hc -
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k p hInv.2
  have hag := next_agree B (hav35 k hk) hc
  have hcfg : ∃ c0, Translate.cfgAt (seeReset p) (seeReset p).regs._PC = some c0 := by
    obtain ⟨c0, acc0, H, -⟩ := hInv.2
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c0, hs.cfg⟩
  obtain ⟨c0, hc0⟩ := hcfg
  obtain ⟨hreg, hhcr, hscr⟩ :=
    IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc0 hag
  refine ⟨hreg ▸ hh, ?_, ?_⟩
  · change ArmFull.Functions._get_HCR_EL2_Type_TGE ((seeReset s').regs.bank_BitVec_64 .HCR_EL2) = _
    rw [hhcr]
    exact htge
  · change ArmFull.Functions._get_SCR_EL3_Type_IRQ ((seeReset s').regs.bank_BitVec_64 .SCR_EL3) = _
    rw [hscr]
    exact hirq


/-- `RseqCsIsolated` reads only the fields `V1RseqIso.IsoFields` keeps. -/
private theorem rseqCsIsolated_of_isoV {tid : Nat} {k k' : OSWitness.Linux.LinuxK}
    (h : OSWitness.Standard.V1RseqIso.IsoFields k k') (hi : RseqCsIsolated tid k) :
    RseqCsIsolated tid k' := by
  obtain ⟨hr, hg, hs, ho⟩ := h
  intro a ha i hi8
  rw [hr] at ha
  have hv : OSWitness.Linux.VvarByte k' = OSWitness.Linux.VvarByte k := by
    funext va; simp only [OSWitness.Linux.VvarByte, hg]
  rw [hv, hs, ho]
  exact hi a ha i hi8

/-- An env chain keeps the registers (copy of `EnvJoin.envChain_regs`, needed before it). -/
private theorem envChain_regsJ {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {k k' : O.K} {s p : State} (h : EnvChain O D tid k s k' p) : p.regs = s.regs := by
  induction h with
  | done h => exact h.1.symm
  | env h1 _ hq _ _ ih => exact ih.trans (hq.trans h1.1.symm)

/-- The window is downward closed. -/
private theorem inWindow_mono {x : RealRun} {main : Nat} {ys : List State} {i0 : Nat}
    {ret : BitVec 64} {i i' : Nat} (h : InWindow x main ys i0 ret i) (h0 : i0 ≤ i') (h1 : i' ≤ i) :
    InWindow x main ys i0 ret i' :=
  ⟨h0, fun j sj hj hj' => h.2 j sj hj (by omega)⟩

include hCL hS4 hP hClean hDraws in
/-- **J6'T-NC, the card from the non-call `TrustV` body** (contract claim 3, C3; Doug D2,
guard (A)): `card_v1T` with `TrustVBodyNC` in place of `TrustVBody`. The card discharges the
guard itself: inside its window every view step has a non-synchronous decomposition (its
witnessed chain ends in a body state, whose entries are interrupts, `irq_of_bodyV`).
(Original J6'T docstring follows.)
 For every execution of the v1 Linux deployment, the view
`TrustV` gives (one existential; `trustV_seqView`: it is a `SeqViewV1` view) satisfies: at every
card entry, an EL0 view state `s0` at own-step boundary `i0` whose user side (the run's: `hys`)
satisfies `CardEntryU`, the line holds (`LinuxQuiet ∧ BodyXV` with `g0 := track s0.regs.gpr`, so
`g0.x0/x1/x30 = pa/pb/ret`) or has returned or left EL0 at every boundary `i` of the card window
reached before the first block and the first stop.
Discharged: everything `card_v1X` discharges; the entry's `BodyXV` (surge `bodyXV_of_entry`, its
system half from `TrustV`'s window clause at `i0`), the entry's `LinuxQuiet` (`TrustV`), `hout`/`hx`
(`CardEntryU.retLine/retLow`), the inventory facts at `inv = invNoLs64` (the card fetches no LS64
form: `Words.form_noLs64`). `Trust`/`hSingle` are gone: `TrustV` carries the view.
Inputs, by class: trusted `hTV` (deployment premise `TrustV`); OPEN, B1/B2: `hRes` (resume
re-establishes `BodyXV`; its target's system half is `TrustV`'s), `hEnv` (an env chain keeps the
line; its endpoint's system half, view on `F` and quietness are `TrustV`'s `OwnStepW`). Both are
stated for every `g0` and object values.
The EL0 hypothesis at `i0` is about the view state; the run fixes only its user side. Scope:
POST-SEAL entries only (`Sealed` at `s0`, a run fact; Doug option A). -/
theorem card_v1TNC {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop}
    {L : RealRun → (linuxOS vvar vdso fa).K → List State → List (linuxOS vvar vdso fa).K → Prop}
    (base lb : BitVec 64)
    (img : IsaWitness.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64)
    (hRes : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) k p t s' k',
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → EntryStep real p t →
      (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s') →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧ ResidentX base g0.x0 g0.x1 s') →
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s')
    (hEnv : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) {k s kp p},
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
        base g0 p)
    (Gx : State → OSWitness.Linux.LinuxK → OSWitness.Linux.LinuxK → State → Prop)
    (hGx0 : ∀ s0 kE pa pb, CardEntryS base pa pb s0 → Gx s0 kE kE s0)
    (hGxcyc : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) s0 kE k p s', Gx s0 kE k p →
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → UserCycle real inv p s' →
      (∀ x : BitVec 64, x.getLsbD 55 = false →
        Translate.el0ReadByte? s' x = Translate.el0ReadByte? p x) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧ ResidentX base g0.x0 g0.x1 s') →
      Gx s0 kE k s')
    (hGxres : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) s0 kE k p t s' k', Gx s0 kE k p →
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → EntryStep real p t →
      (∀ x, Translate.el0ReadByte? t x = Translate.el0ReadByte? p x) →
      (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s') →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧ ResidentX base g0.x0 g0.x1 s') →
      Gx s0 kE k' s')
    (hGxenv : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) s0 kE {k s kp p},
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s → Gx s0 kE k s →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s kp p →
      (p.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 p ∧ ResidentX base g0.x0 g0.x1 p ∧
        ViewKept (linuxOS vvar vdso fa) F k (userSide s) kp (userSide p)) →
      Gx s0 kE kp p)
    (sealOff : Nat)
    (hTV : ∀ x, D.Executes x → ∃ (k0 : OSWitness.Linux.LinuxK) (ys : List State)
        (ks : List OSWitness.Linux.LinuxK),
      SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧ L x k0 ys ks ∧
      CertiFFI.Generic.Deploy.TrustVBodyNC vvar vdso fa real D tidOf main F base lb img sealOff x
        ys ks)
    (x : RealRun) (hx' : D.Executes x) :
    ∃ (k0 : (linuxOS vvar vdso fa).K) (ys : List State) (ks : List (linuxOS vvar vdso fa).K),
      SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧ L x k0 ys ks ∧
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
          Final a0 a1 a2 a3 b0 b1 b2 b3 (track s0.regs.gpr) s ∧ Gx s0 kE k s) ∨
          s.regs.PSTATE.EL ≠ 0#2) x main ys ks j) →
        (∀ s k, prevState x main ys i = some s → ks[i]? = some k →
          (LinuxQuiet (tidOf main) F k (userSide s) ∧
            BodyXV I hI inv (XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
              base (track s0.regs.gpr) s) ∨
          ((s.regs._PC = ret ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 (track s0.regs.gpr) s ∧
            Gx s0 kE k s) ∨ s.regs.PSTATE.EL ≠ 0#2)) ∧
        (∀ j s s' k k' kp p, i0 ≤ j → j < i → prevState x main ys j = some s →
          ys[j]? = some s' → ks[j]? = some k → ks[j + 1]? = some k' →
          EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s kp p →
          (p.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb p ∧ ResidentX base pa pb p ∧
            ViewKept (linuxOS vvar vdso fa) F k (userSide s) kp (userSide p)) →
          SailCycleV42 real p s' → p.regs.PSTATE.EL = 0#2 → s'.regs.PSTATE.EL = 0#2 →
          ∀ y : BitVec 64, y.getLsbD 55 = false →
            Translate.el0ReadByte? s' y = Translate.el0ReadByte? p y) := by
  subst hfull
  obtain ⟨k0, ys, ks, hV, hLx, hT⟩ := hTV x hx'
  obtain ⟨-, -, hlen, -, -, -⟩ := id hV
  refine ⟨k0, ys, ks, hV, hLx, ?_⟩
  intro i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hkE hel0 hU hSeal hFc i hwin hi hnb hns
  obtain ⟨hQ, hWin, hOwn⟩ := hT i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hel0 hU hSeal
  have hS0 : CardEntryS base pa pb s0 :=
    (hWin i0 s0 ⟨Nat.le_refl _, fun _ _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩ hs0 hel0
      (fun _ _ _ _ _ h1 h2 _ _ _ _ => absurd h2 (Nat.not_lt.mpr h1))).1
  have hB0 := bodyXV_of_entry I hI _ hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 base pa pb
    ret lb img s0 hU hS0 hel0 (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub
    Words.invNoLs64_of_full
  have hi0 : i0 ≤ i := hwin.1
  have hout : ¬ InLine base 35 ret := hU.retLine
  have hx : ret.toNat < 2 ^ 55 := hU.retLow
  have e0 : (track s0.regs.gpr).x0 = pa := hU.x0
  have e1 : (track s0.regs.gpr).x1 = pb := hU.x1
  have e30 : (track s0.regs.gpr).x30 = ret := hU.x30
  subst e0 e1 e30
  have havN : ∀ k : Nat, k + 1 < 35 → FormAvoidsOkPL @scallPT userPcall Words.invNoLs64
      (rebuildAvoid ++ btLocs) (words k) :=
    fun k hk => Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all k hk)
  have hav35 : ∀ k : Nat, k < 35 → FormAvoidsOkPL @scallPT userPcall
      Words.invNoLs64 rebuildAvoid (words k) := by
    intro k hk
    by_cases h34 : k + 1 < 35
    · exact IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop (havN k h34)
    · have : k = 34 := by omega
      subst this
      exact Words.formAvoidsOkPL_sub Words.invNoLs64_sub Hav.hav_ret
  have hGs0 := hGx0 s0 kE _ _ hS0
  generalize track s0.regs.gpr = g0 at *
  have hkind : ∀ p t, BodyXV I hI Words.invNoLs64
      (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → EntryStep real p t →
      (entryOf p t).kind ≠ .sync :=
    fun p t ⟨⟨k, hk, hpc, hInv, _⟩, hh⟩ hE =>
      (irq_of_bodyV I hI _ hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0 p t ⟨⟨k, hk, hpc, hInv⟩, hh⟩ hE).2
  have hbody : ∀ p, BodyXV I hI Words.invNoLs64
      (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p →
      BodyV I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 base g0
        p := by
    rintro p ⟨⟨k, hk, hpc, hInv, -⟩, hh⟩
    exact ⟨⟨k, hk, hpc, hInv⟩, hh⟩
  have hrf : ∀ p s', BodyXV I hI Words.invNoLs64
      (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      UserCycle real Words.invNoLs64 p s' →
      ∀ y : BitVec 64, y.getLsbD 55 = false →
        Translate.el0ReadByte? s' y = Translate.el0ReadByte? p y := by
    rintro p s' ⟨⟨k, hk, -, hInv, hX⟩, -⟩ hc y hy
    exact body_read_frame I hI _ hCL hS4 hP hClean hDraws base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2
      b3 g0 k p s' hk (hav35 k hk) hInv hX hc y hy
  have hentry := entryMem_of_route I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 base g0
    (exit_of_body I hI Words.invNoLs64 hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0)
    (fun p t hB hE =>
      (irq_of_bodyV I hI Words.invNoLs64 hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0 p t hB hE).1)
  have ncMono : ∀ {n} m, CertiFFI.Generic.Deploy.NoCallSince (linuxOS vvar vdso fa) real D
      (tidOf main) x main ys ks i0 n → m ≤ n →
      CertiFFI.Generic.Deploy.NoCallSince (linuxOS vvar vdso fa) real D (tidOf main) x main ys
        ks i0 m :=
    fun _ h hm j s s' k k' a b => h j s s' k k' a (by omega)
  have hline : ∀ iE, i0 ≤ iE → iE ≤ i → CertiFFI.Generic.Deploy.NoCallSince (linuxOS vvar vdso fa)
      real D (tidOf main) x main ys ks i0 iE → ∀ s k, prevState x main ys iE = some s →
      ks[iE]? = some k →
      (LinuxQuiet (tidOf main) F k (userSide s) ∧
        BodyXV I hI Words.invNoLs64 (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3
          b0 b1 b2 b3 base g0 s ∧ (RseqCsIsolated (tidOf main) k ∧ Gx s0 kE k s)) ∨
      ((s.regs._PC = g0.x30 ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s ∧
        (RseqCsIsolated (tidOf main) k ∧ Gx s0 kE k s)) ∨ s.regs.PSTATE.EL ≠ 0#2) :=
    fun iE h1 h2 hnc s k hsi hki =>
    card_lineX I hI _ (OSWitness.Standard.linuxQuietLaws_spine vvar vdso fa (tidOf main) F)
    (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3 base g0
    (card_stepSafeW I hI _ hCL hS4 hP hClean hDraws
      a0 a1 a2 a3 b0 b1 b2 b3 base g0 hout hx havN words_noEret Words.invNoLs64_of_full)
    (hostCfg_cycle I hI _ (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2
        b3 base g0 hav35)
    (quietCyc_of_frameLow I hI _ (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0
      b1 b2 b3 base g0 (fun k s t hk hInv hX hc => body_read_frame I hI _ hCL hS4 hP hClean
        hDraws base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s t hk (hav35 k hk) hInv hX hc))
    (fun k p t hq hB hE => entryQ_of_route I hI _ a0 a1 a2 a3 b0 b1 b2 b3 base g0
      (exit_of_body I hI _ hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0)
      (fun p t hB hE => (irq_of_bodyV I hI _ hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0 p t hB hE).1)
      k p t hq (hbody p hB) hE)
    (fun p t hB hE hs => absurd hs (hkind p t hB hE))
    (fun _ p t hB hE => noEmu_of_kind (hkind p t hB hE))
    _ (fun s' => s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧
      ResidentX base g0.x0 g0.x1 s')
    (fun k p t s' k' hB he hev hv hR =>
      hRes a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR)
    (fun k s => RseqCsIsolated (tidOf main) k ∧ Gx s0 kE k s)
    (fun ⟨hq, hB, hiso, _⟩ he hP => hEnv a0 a1 a2 a3 b0 b1 b2 b3 g0 ⟨hq, hB⟩ he hFc
      (fun hel => ⟨(hP hel).1, (hP hel).2.1, (hP hel).2.2, (quiet_envChain he hq hiso).1⟩))
    (fun _ p s' ⟨hiso, hg⟩ hB hu hR =>
      ⟨hiso, hGxcyc a0 a1 a2 a3 b0 b1 b2 b3 g0 s0 kE _ p s' hg hB hu (hrf p s' hB hu) hR⟩)
    (fun _ p t s' k' ⟨hiso, hg⟩ hB he hev hv hR => ⟨rseqCsIsolated_of_isoV
      (OSWitness.Standard.V1RseqIso.linuxOS_event_resume_iso
        (fun h => absurd h (hkind _ _ hB he)) hev) hiso,
      hGxres a0 a1 a2 a3 b0 b1 b2 b3 g0 s0 kE _ p t s' k' hg hB he (hentry p t (hbody p hB) he)
        hev hv hFc hR⟩)
    (fun ⟨hq, hB, hiso, hg⟩ he hP => ⟨(quiet_envChain he hq hiso).2,
      hGxenv a0 a1 a2 a3 b0 b1 b2 b3 g0 s0 kE hB hg he hP⟩) hlen
    (fun j s s' k k' h1 h2 hs hy hk hk' =>
      ⟨hOwn j s s' k k' h1 (inWindow_mono hwin (by omega) (by omega)) hs hy hk hk'
          (ncMono j hnc (by omega)),
        fun hel => hWin (j + 1) s' (inWindow_mono hwin (by omega) (by omega)) hy hel
          (ncMono (j + 1) hnc (by omega))⟩)
    hs0 hkE (hQ kE hkE).1 hB0 ⟨(hQ kE hkE).2, hGs0⟩ h1 (by omega)
    (fun j j1 j2 => hnb j j1 (by omega))
    (fun j j1 j2 s k hs hk hst => hns j j1 (by omega) s k hs hk
      (hst.imp (fun h => ⟨h.1, h.2.1, h.2.2.2⟩) id)) s k hsi hki
  have hNC : ∀ n, i0 ≤ n → n ≤ i → CertiFFI.Generic.Deploy.NoCallSince (linuxOS vvar vdso fa)
      real D (tidOf main) x main ys ks i0 n := by
    have key : ∀ d, i0 + d ≤ i → CertiFFI.Generic.Deploy.NoCallSince (linuxOS vvar vdso fa)
        real D (tidOf main) x main ys ks i0 (i0 + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        unfold CertiFFI.Generic.Deploy.NoCallSince
        intro j _ _ _ _ h1 h2
        omega
      | succ d ih =>
        intro hn
        have ihn := ih (by omega)
        unfold CertiFFI.Generic.Deploy.NoCallSince
        intro j s s' k k' h1 h2 hs hy hk hk'
        by_cases hjn : j < i0 + d
        · exact ihn j s s' k k' h1 hjn hs hy hk hk'
        have hj : j = i0 + d := by omega
        subst hj
        obtain ⟨kp, p, hc, hP, harms⟩ := hOwn (i0 + d) s s' k k' h1
          (inWindow_mono hwin (by omega) (by omega)) hs hy hk hk' ihn
        have hreg := envChain_regsJ hc
        unfold CertiFFI.Generic.Deploy.StepNC
        refine ⟨kp, p, hc, ?_⟩
        by_cases hsel : s.regs.PSTATE.EL = 0#2
        · rcases hline (i0 + d) h1 (by omega) ihn s k hs hk with ⟨hq, hB, hiso, -⟩ | ⟨hpc, -⟩ | hne
          · have hBp := (hEnv a0 a1 a2 a3 b0 b1 b2 b3 g0 ⟨hq, hB⟩ hc hFc
              (fun hel => ⟨(hP hel).1, (hP hel).2.1, (hP hel).2.2,
                (quiet_envChain hc hq hiso).1⟩)).2
            rcases harms with h | ⟨t, he, hev⟩ | ⟨t, he, hev, hst⟩ | h
            · exact .inl h
            · exact .inr (.inl ⟨t, he, hkind p t hBp he, hev⟩)
            · exact .inr (.inr (.inl ⟨t, he, hkind p t hBp he, hev, hst⟩))
            · exact .inr (.inr (.inr h))
          · exact absurd ⟨hsel, hpc⟩ (hwin.2 (i0 + d) s h1 (by omega) hs)
          · exact absurd hsel hne
        · have hpel : p.regs.PSTATE.EL ≠ 0#2 := by rw [hreg]; exact hsel
          rcases harms with h | ⟨t, he, hev⟩ | ⟨t, he, hev, hst⟩ | h
          · exact absurd h.2.1 hpel
          · exact absurd he.2.1 hpel
          · exact absurd he.2.1 hpel
          · exact .inr (.inr (.inr h))
    intro n hn0 hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn0
    exact key d hn
  refine ⟨fun s k hsi hki => ?_, fun j s s' k k' kp p h1 h2 hs hy hk hk' hc hPp hcyc hel hel' => ?_⟩
  · rcases hline i hi0 (Nat.le_refl _) (hNC i hi0 (Nat.le_refl _)) s k hsi hki with
      ⟨hq, hB, -⟩ | h | h
    · exact .inl ⟨hq, hB⟩
    · exact .inr (.inl ⟨h.1, h.2.1, h.2.2.2⟩)
    · exact .inr (.inr h)
  · have hreg := envChain_regsJ hc
    have hsel : s.regs.PSTATE.EL = 0#2 := by rw [← hreg]; exact hel
    rcases hline j h1 (by omega) (hNC j h1 (by omega)) s k hs hk with
      ⟨hq, hB, hiso, -⟩ | ⟨hpc, -⟩ | hne
    · have hBp := (hEnv a0 a1 a2 a3 b0 b1 b2 b3 g0 ⟨hq, hB⟩ hc hFc
        (fun hel => ⟨(hPp hel).1, (hPp hel).2.1, (hPp hel).2.2,
          (quiet_envChain hc hq hiso).1⟩)).2
      obtain ⟨⟨m, hm, -, hInv, -⟩, -⟩ := id hBp
      exact hrf p s' hBp (userCycle_of_sail I hI _ a0 a1 a2 a3 b0 b1 b2 b3 m hm p s' hInv.2 hcyc
        hel')
    · exact absurd ⟨hsel, hpc⟩ (hwin.2 j s h1 h2 hs)
    · exact absurd hsel hne

end EntryQuiet

end CertiFFI.Generic.Card.LessThanBit
