/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitFrameInv
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitCite
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.FrameV1
public import CertiFFI.Card.Bridge.Chip.Interface.GB10
public import CertiFFI.Card.Rules.Release.Export.SvebUserKeptProj
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBitFrame

F4: the card frame (`CardFrame`, Doug rev 2) for lessThanBit. Register part (`PreservedV1`) per
card cycle (`frameV1All`), across interrupt + resume (`hRes_user`, `hRes_user_frame`,
`hRes_user_ditSsbs_of`) and across env chains (`envChain_regs`).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardNoRetryG
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.OS.Standard.V1Join
open CertiFFI.Card

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option autoImplicit false

theorem presV1_refl (u : UserSide) : PreservedV1 u u :=
  ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem presV1_trans {u0 u1 u2 : UserSide} (h1 : PreservedV1 u0 u1) (h2 : PreservedV1 u1 u2) :
    PreservedV1 u0 u2 :=
  ⟨fun i a b => (h2.1 i a b).trans (h1.1 i a b), h2.2.1.trans h1.2.1,
    h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

/-- An EL0 register frame (`RegFrameV1`: x19..x29 outside the write set, `UserKept`,
`ExtraKept`) gives `PreservedV1` of the user sides. Proved by unfolding only `userSide` /
`userRegs` definitionally (no `projRegs` simp: no auxiliary `_proof_` constants). -/
theorem presV1_of_regFrameV1 {s t : State} (hs : s.regs.PSTATE.EL = 0#2)
    (hR : RegFrameV1 s.regs t.regs) : PreservedV1 (userSide s) (userSide t) := by
  obtain ⟨hG, hUK, hfc, hdit, hss, htr, htro⟩ := hR
  -- projections, so `UserKept` is never unfolded (sve-c: no `UserKept._proof_2` in the term)
  have hsp := CertiFFI.Card.Rules.Release.Export.SvebM1b.userKept_sp hUK
  have hel := CertiFFI.Card.Rules.Release.Export.SvebM1b.userKept_el hUK
  have ht : t.regs.PSTATE.EL = 0#2 := hel.trans hs
  refine ⟨fun i h1 h2 => hG i.val i.isLt ?_, hsp, hfc, ?_, ?_, htr, htro⟩
  · simp only [WriteSet, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · show (if (t.regs.PSTATE.EL == 0#2) = true then t.regs.PSTATE.DIT else _) =
      (if (s.regs.PSTATE.EL == 0#2) = true then s.regs.PSTATE.DIT else _)
    rw [ht, hs]
    exact hdit
  · show (if (t.regs.PSTATE.EL == 0#2) = true then t.regs.PSTATE.SSBS else _) =
      (if (s.regs.PSTATE.EL == 0#2) = true then s.regs.PSTATE.SSBS else _)
    rw [ht, hs]
    exact hss

theorem regFrameV1_of_eq {A B : Regs} (h : B = A) : RegFrameV1 A B := h ▸ regFrameV1_refl A

/-- `TrustV`'s `CardEntryS.feat` is the chip's: every gb10 core (Cortex-X925 and A725)
implements FEAT_DIT and FEAT_SSBS (`GB10Data`; reviewer-2: decide over every core). -/
theorem gb10_dit_ssbs : ∀ i : Fin 20,
    (IsaWitness.Chip.GB10.core i).implemented .FEAT_DIT = some true ∧
      (IsaWitness.Chip.GB10.core i).implemented .FEAT_SSBS = some true := by
  decide

/-- Doug D2404 (a): FEAT_NV2, FEAT_GCS, FEAT_PMUv3_ICNTR and FEAT_AA32EL0 are decided NOT implemented
on every gb10 core (`GB10Data`); `CardEntryS.featOff` / `.a64` cite them. -/
theorem gb10_feat_off : ∀ i : Fin 20,
    (IsaWitness.Chip.GB10.core i).implemented .FEAT_NV2 = some false ∧
      (IsaWitness.Chip.GB10.core i).implemented .FEAT_GCS = some false ∧
      (IsaWitness.Chip.GB10.core i).implemented .FEAT_PMUv3_ICNTR = some false ∧
      (IsaWitness.Chip.GB10.core i).implemented .FEAT_AA32EL0 = some false := by
  decide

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

private theorem el0_of_bodyXVF {X : State → Prop} {a0 a1 a2 a3 b0 b1 b2 b3 base : BitVec 64}
    {g0 : Rs} {p : State} (h : BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p) :
    p.regs.PSTATE.EL = 0#2 := by
  obtain ⟨⟨k, hk, -, hInv, -⟩, -⟩ := h
  obtain ⟨c0, acc0, H, -⟩ := hInv.2
  exact H.ready.el0

open OSWitness.Linux (linuxOS) in
include hCL hS4 hP hClean hDraws in
/-- Framed result on the same view, independent of how the cut was reached. -/
theorem card_viewFrame {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop} (base lb : BitVec 64) (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64) (sealOff : Nat)
    (hFlow : LowHalfFootprint F)
    (x : RealRun) (k0 : OSWitness.Linux.LinuxK) (ys : List State) (ks : List OSWitness.Linux.LinuxK)
    (hlen : ks.length = ys.length + 1)
    (hT : TrustVBody vvar vdso fa real D tidOf main F base lb img sealOff x ys ks) :
        CardLtbV1Body I hI inv vvar vdso fa D tidOf main F base lb img sealOff flow
          (CertiFFI.Card.CardFrame (linuxOS vvar vdso fa).space F (fun _ => False) 0)
          (fun u0 => CertiFFI.Card.CardOwnWrites (fun _ => False) (CertiFFI.Card.OS.Standard.abiView u0).sp 0)
          x k0 ys ks := by
  have h := card_viewT I hI inv hCL hS4 hP hClean hDraws base lb
    img hfull
    (card_hRes I hI inv base
      (fun a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR =>
        hRes_user I hI inv hS4 base a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR)
      (card_hInvK I hI inv hCL hS4 hP hClean hDraws base hfull))
    (card_hEnv I hI inv hCL hS4 hP hClean hDraws base hfull)
    (FrameInv vvar vdso fa F)
    (fun _ _ _ _ hS => ⟨presV1_refl _, fun _ _ _ => rfl, fun _ => hS.feat⟩)
    (fun a0 a1 a2 a3 b0 b1 b2 b3 g0 s0 kE k p s' ⟨hpres, hcont, _⟩ hB hu hrf hR => by
      have help := el0_of_bodyXVF I hI inv hB
      obtain ⟨⟨m, hm, -, hInv, -⟩, -⟩ := id hB
      refine ⟨presV1_trans hpres (presV1_of_regFrameV1 help (frameV1All I hI inv hCL hS4 hP
        hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 m hm p s' hInv hu)), fun va hF hlo => ?_,
        fun hel => (hR hel).1.feat⟩
      have e : (userSide s').mem va = (userSide p).mem va := hrf va hlo
      simp only [AddrSpaceSpec.content, e]
      exact hcont va hF hlo)
    (fun a0 a1 a2 a3 b0 b1 b2 b3 g0 s0 kE k p t s' k' ⟨hpres, hcont, hfeat⟩ hB he hent hev hv
        hFc hR => by
      have help := el0_of_bodyXVF I hI inv hB
      obtain ⟨-, -, hg, -, -⟩ :=
        hRes_user I hI inv hS4 base a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR
      obtain ⟨hsp, hfpcr, -, htr, htro⟩ :=
        hRes_user_frame I hI inv hS4 base a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hv
      obtain ⟨hdit, hss⟩ := hRes_user_ditSsbs_of I hI inv hS4 base a0 a1 a2 a3 b0 b1 b2 b3 g0 k
        p t s' k' hB he hev hv (hfeat help).1 (hfeat help).2
      have hPV : PreservedV1 (userSide p) (userSide s') :=
        ⟨fun i _ _ => (by show s'.regs.gpr[i] = p.regs.gpr[i]; rw [hg]), hsp, hfpcr, hdit,
          hss, htr, htro⟩
      refine ⟨presV1_trans hpres hPV, fun va hF hlo => ?_, fun hel => (hR hel).1.feat⟩
      have e : (userSide t).mem va = (userSide p).mem va := hent va
      refine (hv.2.2 va hF).trans ?_
      simp only [AddrSpaceSpec.content, e]
      exact hcont va hF hlo)
    (fun a0 a1 a2 a3 b0 b1 b2 b3 g0 s0 kE k s kp p hB ⟨hpres, hcont, _⟩ he hP => by
      have hels := el0_of_bodyXVF I hI inv hB
      obtain ⟨_, hreg⟩ := envChain_regs he
      have help : p.regs.PSTATE.EL = 0#2 := by rw [hreg]; exact hels
      exact ⟨presV1_trans hpres (presV1_of_regFrameV1 hels (by rw [hreg]; exact regFrameV1_refl _)),
        fun va hF hlo => ((hP help).2.2.2.2 va hF).trans (hcont va hF hlo),
        fun _ => (hP help).1.feat⟩)
    sealOff x ys ks hlen hT
  intro i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hkE hel0 hU hSeal hFc i hwin hi hnb hns
  have hfr : ∀ k s, FrameInv vvar vdso fa F s0 kE k s →
      CardFrame (linuxOS vvar vdso fa).space F (fun _ => False) 0 kE (userSide s0) k (userSide s) :=
    fun _ _ ⟨hp, hc, _⟩ => ⟨hp, fun va hF _ _ => hc va hF (hFlow va hF)⟩
  obtain ⟨hst, hown⟩ := h i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hkE hel0 hU hSeal hFc i
    hwin hi hnb (fun j h1 h2 s k hs hk hst => hns j h1 h2 s k hs hk
      (hst.imp (fun hr => ⟨hr.1, hr.2.1.2, hfr k s hr.2.2⟩) id))
  refine ⟨fun s k hsi hki => ?_, fun j s s' k k' kp p h1 h2 hs hy hk hk' hc hPp hcyc hel hel' =>
    fun va hlo hne => absurd (hown j s s' k k' kp p h1 h2 hs hy hk hk' hc hPp hcyc hel hel' va hlo)
      hne⟩
  rcases hst s k hsi hki with ⟨hq, hB⟩ | ⟨hpc, hF, hG⟩ | hel
  · exact .inl ⟨hq, hB⟩
  · exact .inr (.inl ⟨hpc, hF.2, hfr k s hG⟩)
  · exact .inr (.inr hel)

open OSWitness.Linux (linuxOS) in
include hCL hS4 hP hClean hDraws in
/-- **F4, generalized over a per-view fact `L` of the trusted view** (`TrustVP … L`; `L` is carried
to the same view in the conclusion). `card_v1C'` is `L := True`; the launch-bound card is
`L := LaunchPin`. -/
/- F4: the lessThanBit card with its frame (`CardLtbV1F`, `W := ⊥`, `depth := 0`): at return,
`PreservedV1` and the content of every `F` byte are the entry's; every own card cycle (from a
TrustV endpoint) leaves every low-half byte of the EL0 view unchanged. Premise: `TrustV`. Citation
side condition `hFlow`: `F` lies in the low half (bit 55 clear; the cited frame region). -/
theorem card_v1C'P {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop} (base lb : BitVec 64) (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64) (sealOff : Nat)
    (hFlow : LowHalfFootprint F)
    {L : RealRun → (linuxOS vvar vdso fa).K → List State → List (linuxOS vvar vdso fa).K → Prop}
    (hTV : TrustVP vvar vdso fa real D tidOf main F base lb img sealOff L) :
    ∀ (x : RealRun), D.Executes x →
      ∃ (k0 : (linuxOS vvar vdso fa).K) (ys : List State) (ks : List (linuxOS vvar vdso fa).K),
        SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧ L x k0 ys ks ∧
        CardLtbV1Body I hI inv vvar vdso fa D tidOf main F base lb img sealOff flow
          (CertiFFI.Card.CardFrame (linuxOS vvar vdso fa).space F (fun _ => False) 0)
          (fun u0 => CertiFFI.Card.CardOwnWrites (fun _ => False) (CertiFFI.Card.OS.Standard.abiView u0).sp 0)
          x k0 ys ks := by
  intro x hx
  obtain ⟨k0, ys, ks, hV, hLx, hT⟩ := hTV x hx
  exact ⟨k0, ys, ks, hV, hLx, card_viewFrame I hI inv hCL hS4 hP hClean hDraws base lb img hfull
    sealOff hFlow x k0 ys ks hV.2.2.1 hT⟩

open OSWitness.Linux (linuxOS) in
include hCL hS4 hP hClean hDraws in
/-- **F4: the lessThanBit card with its frame** (`CardLtbV1F`, `W := ⊥`, `depth := 0`): at return,
`PreservedV1` and the content of every `F` byte are the entry's; every own card cycle (from a
TrustV endpoint) leaves every low-half byte of the EL0 view unchanged. Premise: `TrustV`. Citation
side condition `hFlow`: `F` lies in the low half (bit 55 clear; the cited frame region). -/
theorem card_v1C' {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop} (base lb : BitVec 64) (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64) (sealOff : Nat)
    (hFlow : LowHalfFootprint F)
    (hTV : TrustV vvar vdso fa real D tidOf main F base lb img sealOff) :
    CardLtbV1F I hI inv vvar vdso fa D tidOf main F base lb img sealOff flow (fun _ => False)
      0 := fun x hx =>
  let ⟨k0, ys, ks, hV, _, hB⟩ := card_v1C'P I hI inv hCL hS4 hP hClean hDraws base lb img hfull
    sealOff hFlow (trustVP_of_trustV hTV) x hx
  ⟨k0, ys, ks, hV, hB⟩

open OSWitness.Linux (linuxOS) in
include hCL hS4 hP hClean hDraws in
/-- **The launch-bound lessThanBit card** (D2042 Card head; burn-3 FAIL 00:15Z fix (1)): from
`TrustVL … entryPC AtLaunch` (TrustV with the launch binding inside its one trusted view),
`CardLtbV1Launched … flow ⊥ 0 entryPC AtLaunch`. Premise: `TrustVL`; citation condition
`hFlow : LowHalfFootprint F`. CONDITIONAL: non-vacuity witness pending (reviewer-2 D2049). -/
theorem card_v1C'_launched {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop} (base lb : BitVec 64) (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64) (sealOff : Nat) (hFlow : LowHalfFootprint F)
    {entryPC : VA} {AtLaunch : (linuxOS vvar vdso fa).K → State → Prop}
    (hTV : TrustVL vvar vdso fa real D tidOf main F base lb img sealOff entryPC AtLaunch) :
    CardLtbV1Launched I hI inv vvar vdso fa D tidOf main F base lb img sealOff flow (fun _ => False)
      0 entryPC AtLaunch := fun x hx =>
  let ⟨k0, ys, ks, hV, hLx, hB⟩ :=
    card_v1C'P I hI inv hCL hS4 hP hClean hDraws base lb img hfull sealOff hFlow hTV x hx
  ⟨k0, ys, ks, hV, hLx, hB⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
