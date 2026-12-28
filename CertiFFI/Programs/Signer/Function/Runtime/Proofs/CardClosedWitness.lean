/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealStack
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR.Reached
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerFacts
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.ReachedBody
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CardClosed
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.ImageStoredSigner
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
public import CertiFFI.Card.WitnessType
public import CertiFFI.Programs.Signer.Interface.Facts
/-!
# First lessThanBit instruction at the synthesized A2 sealed entry

D2504/D2508. Both registered `_reached` witnesses use one deployment with two executions.
The first starts at the sealed card entry and executes one successful LDP.
At its only step the environment chain is reflexive and the same kernel record
occurs at both boundaries. The entry window extends through the successor.
The second execution starts at the ELF entry with the signer image stored.
It exercises the positive launch pin. It supplies no per-step exercise.

Each result comes from the registered card theorem with a per-view predicate
proved on these executions. The predicate fixes the returned lists on the first
run. Its own-write law rules out a changed byte on that very view. The generated
joint exercise also exhibits the four live parents there.

This is a satisfiability witness only. The wrapped load base puts the card on
a mapped null page. Both object pointers are zero and alias, the return address
is zero and the filter permits every call. The launch pin at the card entry is
vacuous. The separate ELF launch has an empty user map. Neither run exhibits
a deployed signer executing startup through the seal. T0 supplies separate
deployment evidence and contributes no Lean premise.

The older `_witness` declarations cover the two zero-step launch views under
the former D2484 exemptions. They remain available for compatibility and
regression tests. D2508 retires those exemptions for both registered claims.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime.A2W
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Abi (imageStored)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR

/-! ## The record and the image -/

/-- The entry state of `runR`. -/
private abbrev sR : State := stR

/-- The record: load base `lbW` (wrapped), rseq area `0x140` (on the witness page). -/
private def rA : LaunchRecord where
  vvar := 0x7fff00000000#64
  vdso := 0x7fff00004000#64
  fa := fun _ _ _ => .allow
  base := lbW Facts.lessThanBitOff
  stackLo := 0x7fffeffff000#64
  stackHi := 0x7ffff0000000#64
  rseqArea := 0x140#64
  main := 0
  tidOf := id

/-- The lessThanBit card in the signer image: entry offset `Facts.lessThanBitOff`, 140 bytes. -/
private abbrev imgL : IsaWitness.Std.UserView.Abi.Image := imgR Facts.lessThanBitOff

private theorem cardEntryU_R :
    CardEntryU sealLRW 0 0 0 sealLRW 0 0 0 (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff)
      0#64 0#64 0#64 rA.base imgL (userSide sR) := cardEntryU_stR _

private theorem sealed_R : Sealed rA.base Facts.sealOff (userSide sR) := sealed_stR (by decide)

private theorem cardEntryS_R : CardEntryS (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) 0#64 0#64 sR := cardEntryS_stR _

private theorem residentX_R : ResidentX (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) 0#64 0#64 sR := residentX_stR _

/-! ## The launch records' stack page -/

/-- `va` is in the record's stack reservation (one page). -/
private def InStack (va : OSWitness.Machine.VA) : Prop :=
  rA.stackLo.toNat ≤ va.toNat ∧ va.toNat < rA.stackHi.toNat

private instance (va : OSWitness.Machine.VA) : Decidable (InStack va) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `k` with the record's stack page recorded as stack growth area (private anonymous read-write),
as `execve` leaves it (`LaunchK`'s last clause). -/
private def withStack (k : OSWitness.Linux.LinuxK) : OSWitness.Linux.LinuxK :=
  { k with
    stackReserve := InStack
    regions := fun va => if InStack va then some ⟨OSWitness.Linux.dataPerms, .anon⟩
      else k.regions va }

private theorem launchK_withStack {k : OSWitness.Linux.LinuxK} {tid : Nat}
    (h : OSWitness.Linux.LaunchK k tid) : OSWitness.Linux.LaunchK (withStack k) tid := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun va hv => ite_eq_left hv, h11, h12⟩

/-! ## `runR`: the launch at `sR` -/

/-- The launch kernel record of `runR`: `launchKFor sR tid` with thread `tid`'s rseq area
registered at `rA.rseqArea` (length 32, arm64 `RSEQ_SIG`) and the stack page. -/
private abbrev kR (tid : Nat) : OSWitness.Linux.LinuxK :=
  withStack { V1LaunchK.launchKFor sR tid with
    rseqReg := fun t => if t = tid then some (rA.rseqArea, 32, 0xd428bc00#32) else none }

private theorem kR_rseq (tid : Nat) (a : OSWitness.Machine.VA × Nat × BitVec 32)
    (h : (kR tid).rseqReg tid = some a) : a.1 = rA.rseqArea := by
  change (if tid = tid then some (rA.rseqArea, 32, 0xd428bc00#32) else none) = some a at h
  simp only [ite_true, Option.some.injEq] at h; rw [← h]

private theorem content_kR (tid : Nat) :
    OSWitness.Linux.space.content (kR tid) (userSide sR) = (userSide sR).mem := by
  funext va
  show ((userSide sR).mem va <|> none) = _
  cases (userSide sR).mem va <;> rfl

private theorem rseqCs_zero :
    OSWitness.Linux.readLE (userSide sR).mem (rA.rseqArea + 8#64) 8 = some 0 := rseqCs_stR

/-- `LinuxQuiet` at `kR` for the signer footprint: `SignerFootprint rA` excludes the rseq kernel
fields of the registration at `rA.rseqArea` and their top-byte aliases. -/
private theorem linuxQuiet_kR (tid : Nat) :
    LinuxQuiet tid (SignerFootprint rA) (kR tid) (userSide sR) where
  handled := fun _ h => (h rfl).elim
  single := rfl
  rseq := fun a h => by
    rw [kR_rseq tid a h, content_kR]
    exact ⟨rseqCs_zero, fun _ hF ⟨w, hw, he⟩ => hF.2.2 ⟨w, he, hw⟩⟩
  low := fun a h i hi => by
    rw [kR_rseq tid a h]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  lazy := fun _ _ h => h

/-- Neither the anonymous stack page nor the default region can host a
vvar byte, including at a tagged alias of any registered rseq_cs byte. -/
private theorem rseqIso_kR (tid : Nat) : RseqCsIsolated tid (kR tid) := fun _ _ _ _ => by
  refine ⟨fun w ⟨r, hr, hb, _⟩ _ => ?_, fun h => h, fun _ _ h => by cases h⟩
  change (if InStack w then some ⟨OSWitness.Linux.dataPerms, .anon⟩
    else some V1LaunchK.fullRegion) = some r at hr
  split at hr <;> cases hr <;> rcases hb with hb | ⟨_, hb⟩ <;> cases hb

private theorem launch_R (tid : Nat) : rA.os.launch.init sR (kR tid) tid :=
  ⟨launchRegs_stR, launchK_withStack (V1LaunchK.launchKFor_launchK _ _), resumeBase_stR,
    btype_stR, dit_stR, Or.inr ssbs_stR, rfl⟩

/-- The run that launches thread `main` at `sR` and stops there (0 executed steps). -/
private abbrev runR : RealRun := V1LaunchView.launchRun rA.os sR (kR (rA.tidOf rA.main)) rA.main

/-! ## `runL`: an ELF launch with the signer image stored -/

/-- The launch state of `runL`: no EL0 memory, PC at the signer's ELF entry `rA.base + entryOff`. -/
private abbrev sL : State := WitnessR.sL Facts.lessThanBitOff Facts.entryOff

private theorem pc_entry : pcL Facts.lessThanBitOff Facts.entryOff = rA.base + BitVec.ofNat 64 SignerImage.entryOff := by decide

/-- The launch kernel record of `runL`: the image's file bytes are stored aside at `rA.base`. -/
private abbrev kL (tid : Nat) : OSWitness.Linux.LinuxK :=
  withStack { V1LaunchK.launchKFor sL tid with
    stored := imageStored hexByteAt rA.base SignerImage.segments }

private theorem elL : sL.regs.PSTATE.EL = 0#2 := rfl

private theorem launch_L (tid : Nat) : rA.os.launch.init sL (kL tid) tid :=
  ⟨launchRegs_sAt _, launchK_withStack (V1LaunchK.launchKFor_launchK _ _), resumeBase_sAt _, rfl, rfl,
    Or.inr rfl, rfl⟩

/-- The run that launches thread `main` at `sL` and stops there. -/
private abbrev runL : RealRun := V1LaunchView.launchRun rA.os sL (kL (rA.tidOf rA.main)) rA.main

set_option maxRecDepth 20000 in
private theorem content_L (tid : Nat) (va : OSWitness.Machine.VA) :
    CertiFFI.Card.OS.Standard.Call.callContent rA.os (.running (kL tid) sL) va =
      imageStored hexByteAt rA.base SignerImage.segments va := by
  show ((userSide sL).mem va <|> (kL tid).stored va) = _
  rw [show (userSide sL).mem va = none from userMem_sAt _ va]
  rfl

/-- **The launch pin's image at `runL`**: the signer's file bytes and zero tails at `rA.base`, and
the launch PC at the ELF entry. -/
private theorem imageAtLaunch_L (tid : Nat) : ImageAtLaunch rA (kL tid) sL :=
  ⟨fun _ hs _ hj => by rw [content_L]; exact signer_imageStored_file _ hs hj,
   fun _ hs _ hf hj => by rw [content_L]; exact signer_imageStored_tail _ hs hf hj,
   pc_entry⟩

/-! ## `TrustV` / `TrustVL` at `E := {runR, runL}` -/

/-- The deployment's executions. -/
private def EA (x : RealRun) : Prop := x = runR ∨ x = runL

private theorem body_R (D : DeploymentConstraints rA.os) :
    TrustVBody rA.vvar rA.vdso rA.fa Rat D rA.tidOf rA.main (SignerFootprint rA)
      (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL Facts.sealOff runR [] [kR (rA.tidOf rA.main)] := by
  intro i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret h0 _ hU _
  obtain ⟨rfl, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
  have hpa : pa = 0#64 := hU.x0.symm.trans cardEntryU_R.x0
  have hpb : pb = 0#64 := hU.x1.symm.trans cardEntryU_R.x1
  subst hpa hpb
  refine ⟨fun k hk => ?_, fun i s _ hs _ => ?_, fun _ _ _ _ _ _ _ _ hy => by simp at hy⟩
  · cases hk; exact ⟨linuxQuiet_kR _, rseqIso_kR _⟩
  · obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState rA.os hs
    exact ⟨cardEntryS_R, residentX_R⟩

private theorem pcL_ne : ¬ sL.regs._PC = rA.base + BitVec.ofNat 64 Facts.lessThanBitOff := by decide

private theorem body_L (D : DeploymentConstraints rA.os) :
    TrustVBody rA.vvar rA.vdso rA.fa Rat D rA.tidOf rA.main (SignerFootprint rA)
      (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL Facts.sealOff runL [] [kL (rA.tidOf rA.main)] := by
  intro i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret h0 _ hU _
  obtain ⟨rfl, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
  have hpc := hU.pc
  rw [CertiFFI.Card.OS.Standard.abiView_userSide _ elL, IsaWitness.Release.Export.SvebAbiView.abiView_pc _ elL] at hpc
  exact (pcL_ne hpc).elim

/-- **`TrustV` at the claims' instance** (`card_v1C'_signer`'s hypothesis), with
`D := signerD rA … EA`. -/
private theorem trustV_A2 (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) :
    TrustV rA.vvar rA.vdso rA.fa Rat (signerD rA path fp F₀ EA) rA.tidOf rA.main
      (SignerFootprint rA) (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL Facts.sealOff := by
  rintro x (rfl | rfl)
  · exact ⟨_, [], [_], V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_R _),
      body_R _⟩
  · exact ⟨_, [], [_], V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_L _),
      body_L _⟩

private theorem pcR_ne :
    ¬ (CertiFFI.Card.OS.Standard.Call.callProj rA.os (.running (kR (rA.tidOf rA.main)) sR)).pc =
      rA.base + BitVec.ofNat 64 SignerImage.entryOff := by
  show ¬ (userRegs sR).pc = _
  rw [pc_stR]; decide

/-- **`TrustVL` at the claims' instance** (`card_v1C_launched_closed`'s hypothesis): the launch pin
`ImageAtLaunch rA` at `entryPC = rA.base + entryOff`. -/
private theorem trustVL_A2 (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) :
    TrustVL rA.vvar rA.vdso rA.fa Rat (signerD rA path fp F₀ EA) rA.tidOf rA.main
      (SignerFootprint rA) (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL Facts.sealOff
      (rA.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch rA) := by
  rintro x (rfl | rfl)
  · refine ⟨_, [], [_], V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_R _),
      fun s0 h0 hpc => ?_, body_R _⟩
    obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
    exact (pcR_ne hpc).elim
  · refine ⟨_, [], [_], V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_L _),
      fun s0 h0 _ => ?_, body_L _⟩
    obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
    exact imageAtLaunch_L _

/-! ## The exercised guards -/

/-- The launch auxv records `AT_BASE = 0` (static PIE), so `LaunchRegs`' `AT_ENTRY` clause is
live. -/
private theorem atBase_R (tid : Nat) : (7, 0#64) ∈ (kR tid).auxv := by
  show (7, 0#64) ∈ V1LaunchK.launchAuxv (userRegs sR).pc; decide +kernel

private theorem atBase_L (tid : Nat) : (7, 0#64) ∈ (kL tid).auxv := by
  show (7, 0#64) ∈ V1LaunchK.launchAuxv (userRegs sL).pc; decide +kernel

/-- The stack page is recorded at both launches. -/
private theorem stack_R (tid : Nat) : (kR tid).stackReserve rA.stackLo := by
  show InStack rA.stackLo; unfold InStack; decide

private theorem stack_L (tid : Nat) : (kL tid).stackReserve rA.stackLo := by
  show InStack rA.stackLo; unfold InStack; decide

private theorem prev_R : prevState runR rA.main [] 0 = some sR :=
  V1LaunchView.launchRun_prevState_zero _ _ _ _

private theorem prev_L : prevState runL rA.main [] 0 = some sL :=
  V1LaunchView.launchRun_prevState_zero _ _ _ _

/-- The launch pin's guard is met at `runL`: its launch PC is the ELF entry. -/
private theorem pin_L : (CertiFFI.Card.OS.Standard.Call.callProj rA.os
    (.running (kL (rA.tidOf rA.main)) sL)).pc = rA.base + BitVec.ofNat 64 SignerImage.entryOff :=
  (imageAtLaunch_L _).2.2

open CertiFFI.Programs.Signer.Function.Deploy in
/-- L27 negative control on the synthetic wrapped-base launch. The card
entry itself qualifies even though this launch cannot supply ProgBehaviour.
This says nothing about reserve persistence on a deployed run. -/
theorem stack_control (path : List UInt8) (fp : State → List Buffer) (F₀ : ArmFull.Feature → Bool) :
    ∃ (r : LaunchRecord) (E : RealRun → Prop) (x : RealRun) (k : OSWitness.Linux.LinuxK) (s : State),
      CardEntryAt r.vvar r.vdso r.fa Rat (signerD r path fp F₀ E) r.tidOf r.main r.base
        SignerFacts.lessThanBit (SignerFootprint r) x [] [k] 0 s k ∧
      k.stackReserve r.stackLo ∧ SignerFootprint r r.stackLo ∧
      ∀ L, ¬ ProgBehaviour r.vvar r.vdso r.fa Rat (signerD r path fp F₀ E) r.tidOf r.main L
        r.base SignerFacts.lessThanBit (SignerFootprint r) := by
  let k := kR (rA.tidOf rA.main)
  have hit : CardEntryAt rA.vvar rA.vdso rA.fa Rat (signerD rA path fp F₀ EA) rA.tidOf
      rA.main rA.base SignerFacts.lessThanBit (SignerFootprint rA) runR [] [k] 0 sR k := by
    refine ⟨.inl rfl, ⟨k, V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf
      (launch_R _)⟩, prev_R, rfl, rfl, ?_⟩
    have himg : cardImage SignerFacts.lessThanBit = imgL := by
      unfold cardImage
      rw [SignerFacts.lessThanBit_code]
      rfl
    refine ⟨sealLRW, 0, 0, 0, sealLRW, 0, 0, 0, 0, 0, 0, ?_, sealed_R⟩
    rw [himg]
    exact cardEntryU_R
  have low := T3.stack_footprint (r := rA) (v := rA.stackLo)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨rA, EA, runR, k, sR, hit, stack_R _, low, T3.no_behaviour_of_stack hit low (stack_R _)⟩

/-! ## The spec-v2 witnesses (`phasec_witness_type%`, the C-claim gate's generated types) -/

section Witness
-- the SveV1Closed instances, as in `LessThanBitClose` (the claims' instance choice)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_Regime
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

/-- The witness's `F₀`: the EL0 ID view of the witness state. -/
private abbrev F0A : ArmFull.Feature → Bool := F0W

/-- The witness deployment: `signerD rA [] (fun _ => []) F0A EA`. -/
private abbrev DA : DeploymentConstraints rA.os := signerD rA [] (fun _ => []) F0A EA

private theorem kR_reg (tid : Nat) :
    (kR tid).rseqReg tid = some (rA.rseqArea, 32, 0xd428bc00#32) := by
  change (if tid = tid then _ else _) = _; simp

/-- Every byte below the witness registration is separated from vvar and
the rseq kernel fields even after discarding the top byte. -/
private theorem small_fp (va : OSWitness.Machine.VA) (h : va.toNat < 0x140) :
    SignerFootprint rA va := by
  refine ⟨Nat.testBit_lt_two_pow (Nat.lt_trans h (by decide)), ?_, ?_⟩
  · rintro ⟨w, he, j, hj, rfl⟩
    simp only [OSWitness.Linux.vvarLen, OSWitness.Linux.vvarPages, OSWitness.Linux.pageBytes] at hj
    change (0x7fff00000000#64 + BitVec.ofNat 64 j).toNat % 2^56 = va.toNat % 2^56 at he
    bv_omega
  · rintro ⟨w, he, b, hb, j, hj, rfl⟩
    simp only [OSWitness.Linux.linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
    change (b.base + BitVec.ofNat 64 j).toNat % 2^56 = va.toNat % 2^56 at he
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      (simp only at he hj; rw [show rA.rseqArea = 0x140#64 from rfl] at he; bv_omega)

private theorem inFc_fp (va : OSWitness.Machine.VA)
    (h : InFc (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) 0#64 0#64 va) :
    SignerFootprint rA va := by
  apply small_fp
  rcases h with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩
  · rw [show rA.base + BitVec.ofNat 64 Facts.lessThanBitOff = 0x80#64 by decide]; bv_omega
  · bv_omega
  · bv_omega

/-- The claims' per-view fact for the witness: the 0-step launch view, with the launch auxv's
`AT_BASE` and the stack page. -/
private def LA (_x : RealRun) (k0 : OSWitness.Linux.LinuxK) (ys : List State)
    (ks : List OSWitness.Linux.LinuxK) : Prop :=
  ys = [] ∧ ks = [k0] ∧ (7, 0#64) ∈ k0.auxv ∧ k0.stackReserve rA.stackLo

private theorem seqView_R :
    CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data rA.os Rat DA rA.tidOf rA.main runR
      (kR (rA.tidOf rA.main)) [] [kR (rA.tidOf rA.main)] :=
  V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_R _)

private theorem seqView_L :
    CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data rA.os Rat DA rA.tidOf rA.main runL
      (kL (rA.tidOf rA.main)) [] [kL (rA.tidOf rA.main)] :=
  V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_L _)

private theorem trustVP_A2 : TrustVP rA.vvar rA.vdso rA.fa Rat DA rA.tidOf rA.main
    (SignerFootprint rA)
    (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL Facts.sealOff LA := by
  rintro x (rfl | rfl)
  · exact ⟨_, [], [_], seqView_R, ⟨rfl, rfl, atBase_R _, stack_R _⟩, body_R _⟩
  · exact ⟨_, [], [_], seqView_L, ⟨rfl, rfl, atBase_L _, stack_L _⟩, body_L _⟩

/-- The empty window at its start: `InWindow x main ys i0 ret i0` with `i0 = 0`. -/
private theorem inWindow0 (x : RealRun) (main : Nat) (ys : List State) (ret : BitVec 64) :
    InWindow x main ys 0 ret 0 :=
  ⟨Nat.le_refl 0, fun _ _ _ hj _ => absurd hj (Nat.not_lt_zero _)⟩

/-- A premise over the empty step range `0 ≤ j < 0`. -/
private theorem noJ0 {P : Nat → Prop} : ∀ j, 0 ≤ j → j < 0 → P j :=
  fun _ _ hj => absurd hj (Nat.not_lt_zero _)

/-- The card's first code byte is in `Fc`. -/
private theorem inFc0 : InFc (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) 0#64 0#64 (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff + 0#64) :=
  .inl ⟨0, by decide, rfl⟩

set_option maxHeartbeats 4000000 in
theorem card_v1C'_signer_witness :
    phasec_witness_type% CertiFFI.Programs.Signer.Runtime.card_v1C'_signer
    ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2→.2.2", "concl→∃k0∃ys∃ks.1.2.2.2.2.1",
      "concl→∃k0∃ys∃ks.2→→.2"]
    ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2→.2.2", "concl→∃k0∃ys∃ks.1.2.2.2.2.1",
      "concl→∃k0∃ys∃ks.2→→.2"]
    viaGuards ["CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow"] := by
  have hB := body_R DA 0 sR _ _ _ _ _ _ _ _ _ _ _ prev_R rfl cardEntryU_R sealed_R
  obtain ⟨k0, ys, ks, hV, ⟨rfl, rfl, hat, hstk⟩, hC⟩ :=
    card_v1C'P (I := IsaWitness.Release.Export.SveV1Closed.I0)
      (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean
        (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe
        (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
      (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL rfl Facts.sealOff (signerFootprint_lowHalf rA) trustVP_A2
      runR (.inl rfl)
  have hC0 := hC 0 sR _ _ _ _ _ _ _ _ _ _ _ _ prev_R rfl rfl cardEntryU_R sealed_R inFc_fp 0
    (inWindow0 _ _ _ _) (Nat.zero_le _) noJ0 noJ0
  obtain ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩,
    ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩ := id seqView_R
  obtain ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩ := id hV
  refine ⟨rA, [], fun _ => [], F0A, EA, imgL, trustV_A2 _ _ _,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, body_R _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, prev_R, el_stR,
        hB.2.1 0 sR (inWindow0 _ _ _ _) prev_R el_stR⟩, hB.2.2⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, prev_R, el_stR, cardEntryS_R,
        ⟨_, inFc0, residentX_R.1 _ inFc0⟩, residentX_R.2⟩, hB.2.2⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, prev_R, el_stR, cardEntryS_R,
        residentX_R.1, ⟨0, by decide, residentX_R.2 0 (by decide)⟩⟩, hB.2.2⟩,
    ⟨runR, .inl rfl, _, [], [_], hV, hC⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, atBase_R _, r13 (atBase_R _)⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩,
      body_R _⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, r13⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9,
        ⟨rA.stackLo, stack_R _, l10.1 _ (stack_R _)⟩, l10.2⟩,
      hi⟩⟩, hv⟩, body_R _⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, r13⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10.1, l10.2.1, 1, by decide, by decide,
        l10.2.2 1 (by decide) (by decide)⟩,
      hi⟩⟩, hv⟩, body_R _⟩
  · exact ⟨runR, .inl rfl, _, [], [_], seqView_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, hB⟩
  · exact ⟨runR, .inl rfl, _, [], [_], seqView_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, hB.1 _ rfl⟩, hB.2⟩
  · exact ⟨runR, .inl rfl, _, [], [_], seqView_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R,
      ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, rseqIso_kR _ _ (kR_reg _)⟩, hB.2⟩
  · exact ⟨runR, .inl rfl, _, [], [_], seqView_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, 0, by decide,
      rseqIso_kR _ _ (kR_reg _) 0 (by decide)⟩, hB.2⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, hat, q13 hat⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩, hC⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, q13⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9,
        ⟨rA.stackLo, hstk, m10.1 _ hstk⟩, m10.2⟩, hi'⟩⟩, hv'⟩,
      hC⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, q13⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10.1, m10.2.1, 1, by decide, by decide,
        m10.2.2 1 (by decide) (by decide)⟩,
      hi'⟩⟩, hv'⟩, hC⟩
  · exact ⟨runR, .inl rfl, _, [], [_], hV, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, prev_R, rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp,
      hC 0 sR _ _ _ _ _ _ _ _ _ _ _ _ prev_R rfl rfl cardEntryU_R sealed_R inFc_fp⟩
  · exact ⟨runR, .inl rfl, _, [], [_], hV, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, prev_R, rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, 0, inWindow0 _ _ _ _, Nat.zero_le _, noJ0, noJ0,
      hC0⟩
  · exact ⟨runR, .inl rfl, _, [], [_], hV, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, prev_R, rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, 0, inWindow0 _ _ _ _, Nat.zero_le _, noJ0, noJ0,
      ⟨_, _, prev_R, rfl, hC0.1 _ _ prev_R rfl⟩, hC0.2⟩

/-- The launch pin on runR's view: vacuous (runR's launch PC is not the ELF entry). -/
private theorem pinV_R : LaunchPin rA.vvar rA.vdso rA.fa rA.main
    (rA.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch rA) runR
    (kR (rA.tidOf rA.main)) [] [kR (rA.tidOf rA.main)] := fun s0 h0 hpc => by
  obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
  exact (pcR_ne hpc).elim

/-- The launch pin on runL's view: the signer image at the launch. -/
private theorem pinV_L : LaunchPin rA.vvar rA.vdso rA.fa rA.main
    (rA.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch rA) runL
    (kL (rA.tidOf rA.main)) [] [kL (rA.tidOf rA.main)] := fun s0 h0 _ => by
  obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
  exact imageAtLaunch_L _

/-- runL's launch PC is the ELF entry, whatever the kernel record. -/
private theorem pinPc (k : OSWitness.Linux.LinuxK) :
    (CertiFFI.Card.OS.Standard.Call.callProj rA.os (.running k sL)).pc =
      rA.base + BitVec.ofNat 64 SignerImage.entryOff :=
  (imageAtLaunch_L (rA.tidOf rA.main)).2.2

private theorem seg0_mem : (Facts.load0Vaddr, Facts.load0Filesz, Facts.load0Memsz, SignerImage.seg0) ∈ SignerImage.segments :=
  List.Mem.head _

private theorem seg2_mem : (Facts.load2Vaddr, Facts.load2Filesz, Facts.load2Memsz,
    SignerImage.seg2) ∈ SignerImage.segments :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

private theorem imageR :
    (⟨SignerFacts.lessThanBit.card.entry, SignerFacts.lessThanBit.card.len,
      SignerFacts.lessThanBit.card.code⟩ : IsaWitness.Std.UserView.Abi.Image) = imgR Facts.lessThanBitOff := by
  have e := SignerFacts.lessThanBit_code
  exact congrArg (fun bs => (⟨Facts.lessThanBitOff, Facts.lessThanBitSize, bs⟩ :
    IsaWitness.Std.UserView.Abi.Image)) e

private abbrev kr1 := kR (rA.tidOf rA.main)
private abbrev run1 (t : State) := T3.runN rA.main sR [t] (rA.os.Output kr1)
private def E1 (t : State) (x : RealRun) : Prop := x = run1 t ∨ x = runL
private abbrev D1 (t : State) := signerD rA [] (fun _ => []) F0A (E1 t)

private theorem prev1 (t : State) : prevState (run1 t) rA.main [t] 0 = some sR :=
  Reached.prev_zero _ _ _ _

private theorem distinct1 (t : State) : run1 t ≠ runL := by
  intro e
  have h := congrArg (fun x : RealRun => x.states rA.main) e
  change [t] = [] at h
  contradiction

private def selected1 (t : State) (x : RealRun) (a : OSWitness.Linux.LinuxK)
    (ys : List State) (ks : List OSWitness.Linux.LinuxK) : Prop :=
  LaunchPin rA.vvar rA.vdso rA.fa rA.main (rA.base + BitVec.ofNat 64 SignerImage.entryOff)
    (ImageAtLaunch rA) x a ys ks ∧
  (x = run1 t → a = kr1 ∧ ys = [t] ∧ ks = [kr1, kr1]) ∧
  (x = runL → ys = [] ∧ ks = [a]) ∧ (7, 0#64) ∈ a.auxv ∧ a.stackReserve rA.stackLo

private theorem pin1 (t : State) :
    LaunchPin rA.vvar rA.vdso rA.fa rA.main (rA.base + BitVec.ofNat 64 SignerImage.entryOff)
      (ImageAtLaunch rA) (run1 t) kr1 [t] [kr1, kr1] := by
  intro p hp hpc
  rw [prev1] at hp
  cases hp
  exact (pcR_ne hpc).elim

private theorem seqL1 (t : State) :
    CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data rA.os Rat (D1 t) rA.tidOf rA.main runL
      (kL (rA.tidOf rA.main)) [] [kL (rA.tidOf rA.main)] :=
  V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_L _)

section Suffix
variable {t : State} (hc : SailCycleV42 Rat stR t) (he : t.regs.PSTATE.EL = 0#2)
    (hp : t.regs._PC = (lbW Facts.lessThanBitOff + BitVec.ofNat 64 Facts.lessThanBitOff) + 4) (hs : CardEntryS (lbW Facts.lessThanBitOff + BitVec.ofNat 64 Facts.lessThanBitOff) 0#64 0#64 t)
    (hr : ResidentX (lbW Facts.lessThanBitOff + BitVec.ofNat 64 Facts.lessThanBitOff) 0#64 0#64 t)
include hc he

private theorem seqR1 :
    CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data rA.os Rat (D1 t) rA.tidOf rA.main
      (run1 t) kr1 [t] [kr1, kr1] :=
  Reached.seq1 (O := rA.os) (launch_R _) hc el_stR he

include hp hs hr

private theorem body1 :
    TrustVBody rA.vvar rA.vdso rA.fa Rat (D1 t) rA.tidOf rA.main (SignerFootprint rA)
      (lbW Facts.lessThanBitOff + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL Facts.sealOff (run1 t) [t] [kr1, kr1] := by
  refine Reached.body cardEntryU_R (linuxQuiet_kR _) (rseqIso_kR _)
    cardEntryS_R residentX_R hc he ?_ hs hr
  rw [CertiFFI.Card.OS.Standard.abiView_userSide _ he, IsaWitness.Release.Export.SvebAbiView.abiView_pc _ he, hp]
  decide

private theorem trustP1 :
    TrustVP rA.vvar rA.vdso rA.fa Rat (D1 t) rA.tidOf rA.main (SignerFootprint rA)
      (lbW Facts.lessThanBitOff + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL Facts.sealOff (selected1 t) := by
  rintro x (rfl | rfl)
  · exact ⟨_, _, _, seqR1 hc he, ⟨pin1 t, fun _ => ⟨rfl, rfl, rfl⟩,
      fun e => (distinct1 t e).elim, atBase_R _, stack_R _⟩, body1 hc he hp hs hr⟩
  · exact ⟨_, _, _, seqL1 t, ⟨pinV_L, fun e => (distinct1 t e.symm).elim,
      fun _ => ⟨rfl, rfl⟩, atBase_L _, stack_L _⟩, body_L _⟩

private theorem trustVL1 :
    TrustVL rA.vvar rA.vdso rA.fa Rat (D1 t) rA.tidOf rA.main (SignerFootprint rA)
      (lbW Facts.lessThanBitOff + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL Facts.sealOff
      (rA.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch rA) := by
  intro x hx
  obtain ⟨a, ys, ks, hV, hL, hB⟩ := trustP1 hc he hp hs hr x hx
  exact ⟨a, ys, ks, hV, hL.1, hB⟩

private theorem trustV1 :
    TrustV rA.vvar rA.vdso rA.fa Rat (D1 t) rA.tidOf rA.main (SignerFootprint rA)
      (lbW Facts.lessThanBitOff + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL Facts.sealOff := by
  intro x hx
  obtain ⟨a, ys, ks, hV, _, hB⟩ := trustVL1 hc he hp hs hr x hx
  exact ⟨a, ys, ks, hV, hB⟩

omit hc he hp hs hr in
private theorem notRet : sR.regs._PC ≠ 0#64 := by decide

omit hc hp hs hr in
private theorem nb1 :
    ∀ j, 0 ≤ j → j < 1 → OSWitness.Standard.V1Join.NoBlockAt rA.os Rat (D1 t)
      (rA.tidOf rA.main) (run1 t) rA.main [t] [kr1,kr1] j := by
  intro j _ hj
  have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst j
  exact Reached.noBlock (O := rA.os) (tidOf := rA.tidOf) he

omit hc he hp hs hr in
private theorem ns1 (t : State) (P : OSWitness.Linux.LinuxK → State → Prop) :
    ∀ j, 0 ≤ j → j < 1 → OSWitness.Standard.V1Join.NoStopAt (O := rA.os)
      (fun k s => (s.regs._PC = 0#64 ∧ P k s) ∨ s.regs.PSTATE.EL ≠ 0#2)
      (run1 t) rA.main [t] [kr1,kr1] j := by
  intro j _ hj p a h0 ha h
  have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst j
  rw [prev1] at h0
  cases h0
  exact h.elim (fun e => notRet e.1) (fun e => e el_stR)

omit hc he hp hs hr in
private theorem win1 (t : State) : InWindow (run1 t) rA.main [t] 0 0#64 1 :=
  Reached.window notRet

omit hc he hp hs hr in
private theorem endpoint1 :
    sR.regs.PSTATE.EL = 0#2 →
    CardEntryS (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) 0#64 0#64 sR ∧
    ResidentX (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) 0#64 0#64 sR ∧
    ViewKept rA.os (SignerFootprint rA) kr1 (userSide sR) kr1 (userSide sR) :=
  fun _ => ⟨cardEntryS_R, residentX_R, viewKept_refl _ _ _ _⟩

set_option maxHeartbeats 4000000 in
private theorem signer1 :
    phasec_witness_type% CertiFFI.Programs.Signer.Runtime.card_v1C'_signer
      ["concl→∃k0∃ys∃ks.2→→.2→@selected:CertiFFI.Programs.Signer.Runtime.selectedOwSigner"] []
    viaGuards ["CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow"] := by
  have hD := body1 hc he hp hs hr
  have hT := trustV1 hc he hp hs hr
  have hS := seqR1 hc he
  have hP := trustP1 hc he hp hs hr
  have hB := hD 0 sR _ _ _ _ _ _ _ _ _ _ _ (prev1 t) rfl cardEntryU_R sealed_R
  obtain ⟨k0, ys, ks, hV, ⟨hpin, hsel, _, hat, hstk⟩, hC⟩ :=
    card_v1C'P (I := IsaWitness.Release.Export.SveV1Closed.I0)
      (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean
        (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe
        (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
      (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL rfl Facts.sealOff (signerFootprint_lowHalf rA) hP
      (run1 t) (.inl rfl)
  obtain ⟨ek, ey, es⟩ := hsel rfl
  subst k0 ys ks
  have hA := hC 0 sR _ _ _ _ _ _ _ _ _ _ _ _ (prev1 t) rfl rfl cardEntryU_R sealed_R inFc_fp
  have hC1 := hA 1 (win1 t) (Nat.le_refl _) (nb1 he) (ns1 t _)
  have hOw := hC1.2 0 sR t kr1 kr1 kr1 sR (Nat.zero_le _) (Nat.zero_lt_succ _)
    (prev1 t) rfl rfl rfl (.done ⟨rfl, rfl⟩) endpoint1 hc el_stR he
  obtain ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩,
    ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩ := id hS
  obtain ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩ := id hV
  refine ⟨rA, [], fun _ => [], F0A, E1 t,
    ⟨SignerFacts.lessThanBit.card.entry, SignerFacts.lessThanBit.card.len,
      SignerFacts.lessThanBit.card.code⟩, ?_⟩
  rw [imageR]
  refine ⟨hT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, hD⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, atBase_R _, r13 (atBase_R _)⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩,
      hD⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, r13⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9,
        ⟨rA.stackLo, stack_R _, l10.1 _ (stack_R _)⟩, l10.2⟩,
      hi⟩⟩, hv⟩, hD⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, r13⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10.1, l10.2.1, 1, by decide, by decide,
        l10.2.2 1 (by decide) (by decide)⟩,
      hi⟩⟩, hv⟩, hD⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1,
      ⟨0, sR, t, kr1, kr1, prev1 t, rfl, rfl, rfl, hS.2.2.2.2.1 0 sR t kr1 kr1 (prev1 t) rfl rfl rfl⟩,
      hS.2.2.2.2.2⟩, hD⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, hB⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, hB.1 _ rfl⟩, hB.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R,
      ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, rseqIso_kR _ _ (kR_reg _)⟩, hB.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, 0, by decide,
      rseqIso_kR _ _ (kR_reg _) 0 (by decide)⟩, hB.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, (prev1 t), el_stR,
        hB.2.1 0 sR (inWindow0 _ _ _ _) (prev1 t) el_stR⟩, hB.2.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, (prev1 t), el_stR, cardEntryS_R,
        ⟨_, inFc0, residentX_R.1 _ inFc0⟩, residentX_R.2⟩, hB.2.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, (prev1 t), el_stR, cardEntryS_R,
        residentX_R.1, ⟨0, by decide, residentX_R.2 0 (by decide)⟩⟩, hB.2.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
      el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
      win1 t, prev1 t, rfl, rfl, rfl, hB.2.2 0 sR t kr1 kr1 (Nat.zero_le _) (win1 t) (prev1 t) rfl rfl rfl⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
      el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
      win1 t, prev1 t, rfl, rfl, rfl, kr1, sR, .done ⟨rfl, rfl⟩,
      ⟨el_stR, cardEntryS_R, residentX_R, viewKept_refl _ _ _ _⟩, .inl ⟨hc, el_stR, he, rfl⟩⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
      el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
      win1 t, prev1 t, rfl, rfl, rfl, kr1, sR, .done ⟨rfl, rfl⟩,
      ⟨el_stR, cardEntryS_R, ⟨⟨_, inFc0, residentX_R.1 _ inFc0⟩, residentX_R.2⟩, viewKept_refl _ _ _ _⟩, .inl ⟨hc, el_stR, he, rfl⟩⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
      el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
      win1 t, prev1 t, rfl, rfl, rfl, kr1, sR, .done ⟨rfl, rfl⟩,
      ⟨el_stR, cardEntryS_R, ⟨residentX_R.1, ⟨0, by decide, residentX_R.2 0 (by decide)⟩⟩, viewKept_refl _ _ _ _⟩, .inl ⟨hc, el_stR, he, rfl⟩⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
      el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
      win1 t, prev1 t, rfl, rfl, rfl, kr1, sR, .done ⟨rfl, rfl⟩,
      ⟨el_stR, cardEntryS_R, residentX_R, rfl, (fun _ => rfl), _, inFc_fp _ inFc0, rfl⟩, .inl ⟨hc, el_stR, he, rfl⟩⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hV, hC⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, hat, q13 hat⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩, hC⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, q13⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9,
        ⟨rA.stackLo, hstk, m10.1 _ hstk⟩, m10.2⟩, hi'⟩⟩, hv'⟩,
      hC⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, q13⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10.1, m10.2.1, 1, by decide, by decide,
        m10.2.2 1 (by decide) (by decide)⟩,
      hi'⟩⟩, hv'⟩, hC⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      ⟨0, sR, t, kr1, kr1, prev1 t, rfl, rfl, rfl, hV.2.2.2.2.1 0 sR t kr1 kr1 (prev1 t) rfl rfl rfl⟩,
      hV.2.2.2.2.2⟩, hC⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hV, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, (prev1 t), rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, hA⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hV, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, (prev1 t), rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, 1, win1 t, Nat.le_refl _, nb1 he, ns1 t _,
      hC1⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hV, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, (prev1 t), rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, 1, win1 t, Nat.le_refl _, nb1 he, ns1 t _,
      ⟨t, kr1, rfl, rfl, hC1.1 t kr1 rfl rfl⟩, hC1.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hV, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, (prev1 t), rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, 1, win1 t, Nat.le_refl _, nb1 he, ns1 t _,
      hC1.1, 0, sR, t, kr1, kr1, kr1, sR, Nat.zero_le _, Nat.zero_lt_succ _, prev1 t,
      rfl, rfl, rfl, .done ⟨rfl, rfl⟩, endpoint1, hc, el_stR, he, hOw⟩
  · refine ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨hV, hC⟩, ?_⟩, ?_, ?_, ?_, ?_, trivial⟩
    · rintro ⟨_, hbad⟩
      obtain ⟨i0, s0, kE, a0, a1, a2, a3, b0, b1, b2, b3, pa, pb, ret, hs0, hk0, hel0, hU, hseal, hF,
        i, hw, hlen, hnb, hns, _, j, s, s', k, k', kp, p, hlo, hhi, hs, hy, hk, hk',
        henv, hend, hcyc, hel, hel', va, hl, hn, _⟩ := hbad
      have how := (hC i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hk0 hel0 hU hseal hF
        i hw hlen hnb hns).2 j s s' k k' kp p hlo hhi hs hy hk hk' henv hend hcyc hel hel'
      rcases how va hl hn with h | ⟨n, hn0, _⟩
      · exact h
      · exact Nat.not_lt_zero _ hn0
    · exact ⟨⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1,
          ⟨0, sR, t, kr1, kr1, prev1 t, rfl, rfl, rfl, hS.2.2.2.2.1 0 sR t kr1 kr1 (prev1 t) rfl rfl rfl⟩,
          hS.2.2.2.2.2⟩, hD⟩
    · exact ⟨⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
          ⟨0, sR, t, kr1, kr1, prev1 t, rfl, rfl, rfl, hV.2.2.2.2.1 0 sR t kr1 kr1 (prev1 t) rfl rfl rfl⟩,
          hV.2.2.2.2.2⟩, hC⟩
    · exact ⟨hS, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
          el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
          win1 t, prev1 t, rfl, rfl, rfl, hB.2.2 0 sR t kr1 kr1 (Nat.zero_le _) (win1 t) (prev1 t) rfl rfl rfl⟩
    · exact ⟨hV, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, (prev1 t), rfl,
          rfl, cardEntryU_R, sealed_R, inFc_fp, 1, win1 t, Nat.le_refl _, nb1 he, ns1 t _,
          hC1.1, 0, sR, t, kr1, kr1, kr1, sR, Nat.zero_le _, Nat.zero_lt_succ _, prev1 t,
          rfl, rfl, rfl, .done ⟨rfl, rfl⟩, endpoint1, hc, el_stR, he, hOw⟩


set_option maxHeartbeats 4000000 in
private theorem launched1 :
    phasec_witness_type% CertiFFI.Programs.Signer.Runtime.card_v1C_launched_closed
      ["concl→∃k0∃ys∃ks.2.2→→.2→@selected:CertiFFI.Programs.Signer.Runtime.selectedOwLaunched"] []
    viaGuards ["CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow"] := by
  have hD := body1 hc he hp hs hr
  have hT := trustVL1 hc he hp hs hr
  have hS := seqR1 hc he
  have hP := trustP1 hc he hp hs hr
  have hB := hD 0 sR _ _ _ _ _ _ _ _ _ _ _ (prev1 t) rfl cardEntryU_R sealed_R
  have hI := imageAtLaunch_L (rA.tidOf rA.main)
  obtain ⟨aL, ysL, ksL, hVL, ⟨hpinL, _, hselL, _, _⟩, hCL⟩ :=
    card_v1C'P (I := IsaWitness.Release.Export.SveV1Closed.I0)
      (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean
        (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe
        (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
      (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL rfl Facts.sealOff (signerFootprint_lowHalf rA) hP
      runL (.inr rfl)
  obtain ⟨rfl, rfl⟩ := hselL rfl
  have hJ := hpinL sL prev_L (pinPc aL)
  obtain ⟨k0, ys, ks, hV, ⟨hpin, hsel, _, hat, hstk⟩, hC⟩ :=
    card_v1C'P (I := IsaWitness.Release.Export.SveV1Closed.I0)
      (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean
        (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe
        (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
      (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL rfl Facts.sealOff (signerFootprint_lowHalf rA) hP
      (run1 t) (.inl rfl)
  obtain ⟨ek, ey, es⟩ := hsel rfl
  subst k0 ys ks
  have hA := hC 0 sR _ _ _ _ _ _ _ _ _ _ _ _ (prev1 t) rfl rfl cardEntryU_R sealed_R inFc_fp
  have hC1 := hA 1 (win1 t) (Nat.le_refl _) (nb1 he) (ns1 t _)
  have hOw := hC1.2 0 sR t kr1 kr1 kr1 sR (Nat.zero_le _) (Nat.zero_lt_succ _)
    (prev1 t) rfl rfl rfl (.done ⟨rfl, rfl⟩) endpoint1 hc el_stR he
  obtain ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩,
    ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩ := id hS
  obtain ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩ := id hV
  refine ⟨rA, [], fun _ => [], F0A, E1 t,
    ⟨SignerFacts.lessThanBit.card.entry, SignerFacts.lessThanBit.card.len,
      SignerFacts.lessThanBit.card.code⟩, ?_⟩
  rw [imageR]
  refine ⟨hT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, hD⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, atBase_R _, r13 (atBase_R _)⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩, pin1 t, hD⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, r13⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9,
        ⟨rA.stackLo, stack_R _, l10.1 _ (stack_R _)⟩, l10.2⟩,
      hi⟩⟩, hv⟩, pin1 t, hD⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, r13⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10.1, l10.2.1, 1, by decide, by decide,
        l10.2.2 1 (by decide) (by decide)⟩,
      hi⟩⟩, hv⟩, pin1 t, hD⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1,
      ⟨0, sR, t, kr1, kr1, prev1 t, rfl, rfl, rfl, hS.2.2.2.2.1 0 sR t kr1 kr1 (prev1 t) rfl rfl rfl⟩,
      hS.2.2.2.2.2⟩, pin1 t, hD⟩
  · exact ⟨runL, .inr rfl, _, [], [_], seqL1 t, ⟨sL, prev_L, pin_L, hI⟩, body_L _⟩
  · exact ⟨runL, .inr rfl, _, [], [_], seqL1 t, ⟨sL, prev_L, pin_L, ⟨_, seg0_mem, hI.1 _ seg0_mem⟩,
      hI.2⟩, body_L _⟩
  · exact ⟨runL, .inr rfl, _, [], [_], seqL1 t, ⟨sL, prev_L, pin_L, ⟨_, seg0_mem, 0, by decide,
      hI.1 _ seg0_mem 0 (by decide)⟩, hI.2⟩, body_L _⟩
  · exact ⟨runL, .inr rfl, _, [], [_], seqL1 t, ⟨sL, prev_L, pin_L, hI.1, ⟨_, seg2_mem,
      hI.2.1 _ seg2_mem⟩, hI.2.2⟩, body_L _⟩
  · exact ⟨runL, .inr rfl, _, [], [_], seqL1 t, ⟨sL, prev_L, pin_L, hI.1, ⟨_, seg2_mem, Facts.load2Filesz,
      by decide, by decide, hI.2.1 _ seg2_mem Facts.load2Filesz (by decide) (by decide)⟩, hI.2.2⟩, body_L _⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, hB⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, hB.1 _ rfl⟩, hB.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R,
      ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, rseqIso_kR _ _ (kR_reg _)⟩, hB.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, 0, by decide,
      rseqIso_kR _ _ (kR_reg _) 0 (by decide)⟩, hB.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, (prev1 t), el_stR,
        hB.2.1 0 sR (inWindow0 _ _ _ _) (prev1 t) el_stR⟩, hB.2.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, (prev1 t), el_stR, cardEntryS_R,
        ⟨_, inFc0, residentX_R.1 _ inFc0⟩, residentX_R.2⟩, hB.2.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, (prev1 t),
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, (prev1 t), el_stR, cardEntryS_R,
        residentX_R.1, ⟨0, by decide, residentX_R.2 0 (by decide)⟩⟩, hB.2.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
      el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
      win1 t, prev1 t, rfl, rfl, rfl, hB.2.2 0 sR t kr1 kr1 (Nat.zero_le _) (win1 t) (prev1 t) rfl rfl rfl⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
      el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
      win1 t, prev1 t, rfl, rfl, rfl, kr1, sR, .done ⟨rfl, rfl⟩,
      ⟨el_stR, cardEntryS_R, residentX_R, viewKept_refl _ _ _ _⟩, .inl ⟨hc, el_stR, he, rfl⟩⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
      el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
      win1 t, prev1 t, rfl, rfl, rfl, kr1, sR, .done ⟨rfl, rfl⟩,
      ⟨el_stR, cardEntryS_R, ⟨⟨_, inFc0, residentX_R.1 _ inFc0⟩, residentX_R.2⟩, viewKept_refl _ _ _ _⟩, .inl ⟨hc, el_stR, he, rfl⟩⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
      el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
      win1 t, prev1 t, rfl, rfl, rfl, kr1, sR, .done ⟨rfl, rfl⟩,
      ⟨el_stR, cardEntryS_R, ⟨residentX_R.1, ⟨0, by decide, residentX_R.2 0 (by decide)⟩⟩, viewKept_refl _ _ _ _⟩, .inl ⟨hc, el_stR, he, rfl⟩⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
      el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
      win1 t, prev1 t, rfl, rfl, rfl, kr1, sR, .done ⟨rfl, rfl⟩,
      ⟨el_stR, cardEntryS_R, residentX_R, rfl, (fun _ => rfl), _, inFc_fp _ inFc0, rfl⟩, .inl ⟨hc, el_stR, he, rfl⟩⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hV, hpin, hC⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, hat, q13 hat⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩, hpin, hC⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, q13⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9,
        ⟨rA.stackLo, hstk, m10.1 _ hstk⟩, m10.2⟩, hi'⟩⟩, hv'⟩, hpin, hC⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, q13⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10.1, m10.2.1, 1, by decide, by decide,
        m10.2.2 1 (by decide) (by decide)⟩,
      hi'⟩⟩, hv'⟩, hpin, hC⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      ⟨0, sR, t, kr1, kr1, prev1 t, rfl, rfl, rfl, hV.2.2.2.2.1 0 sR t kr1 kr1 (prev1 t) rfl rfl rfl⟩,
      hV.2.2.2.2.2⟩, hpin, hC⟩
  · exact ⟨runL, .inr rfl, _, [], [_], hVL, ⟨sL, prev_L, pinPc _, hJ⟩, hCL⟩
  · exact ⟨runL, .inr rfl, _, [], [_], hVL, ⟨sL, prev_L, pinPc _, ⟨_, seg0_mem, hJ.1 _ seg0_mem⟩, hJ.2⟩,
      hCL⟩
  · exact ⟨runL, .inr rfl, _, [], [_], hVL, ⟨sL, prev_L, pinPc _, ⟨_, seg0_mem, 0, by decide,
      hJ.1 _ seg0_mem 0 (by decide)⟩, hJ.2⟩, hCL⟩
  · exact ⟨runL, .inr rfl, _, [], [_], hVL, ⟨sL, prev_L, pinPc _, hJ.1, ⟨_, seg2_mem,
      hJ.2.1 _ seg2_mem⟩, hJ.2.2⟩, hCL⟩
  · exact ⟨runL, .inr rfl, _, [], [_], hVL, ⟨sL, prev_L, pinPc _, hJ.1, ⟨_, seg2_mem, Facts.load2Filesz,
      by decide, by decide, hJ.2.1 _ seg2_mem Facts.load2Filesz (by decide) (by decide)⟩, hJ.2.2⟩, hCL⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hV, hpin, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, (prev1 t), rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, hA⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hV, hpin, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, (prev1 t), rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, 1, win1 t, Nat.le_refl _, nb1 he, ns1 t _,
      hC1⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hV, hpin, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, (prev1 t), rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, 1, win1 t, Nat.le_refl _, nb1 he, ns1 t _,
      ⟨t, kr1, rfl, rfl, hC1.1 t kr1 rfl rfl⟩, hC1.2⟩
  · exact ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], hV, hpin, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, (prev1 t), rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, 1, win1 t, Nat.le_refl _, nb1 he, ns1 t _,
      hC1.1, 0, sR, t, kr1, kr1, kr1, sR, Nat.zero_le _, Nat.zero_lt_succ _, prev1 t,
      rfl, rfl, rfl, .done ⟨rfl, rfl⟩, endpoint1, hc, el_stR, he, hOw⟩
  · refine ⟨run1 t, .inl rfl, kr1, [t], [kr1, kr1], ⟨⟨hV, hpin, hC⟩, ?_⟩, ?_, ?_, ?_, ?_, trivial⟩
    · rintro ⟨_, _, hbad⟩
      obtain ⟨i0, s0, kE, a0, a1, a2, a3, b0, b1, b2, b3, pa, pb, ret, hs0, hk0, hel0, hU, hseal, hF,
        i, hw, hlen, hnb, hns, _, j, s, s', k, k', kp, p, hlo, hhi, hs, hy, hk, hk',
        henv, hend, hcyc, hel, hel', va, hl, hn, _⟩ := hbad
      have how := (hC i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hk0 hel0 hU hseal hF
        i hw hlen hnb hns).2 j s s' k k' kp p hlo hhi hs hy hk hk' henv hend hcyc hel hel'
      rcases how va hl hn with h | ⟨n, hn0, _⟩
      · exact h
      · exact Nat.not_lt_zero _ hn0
    · exact ⟨⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1,
          ⟨0, sR, t, kr1, kr1, prev1 t, rfl, rfl, rfl, hS.2.2.2.2.1 0 sR t kr1 kr1 (prev1 t) rfl rfl rfl⟩,
          hS.2.2.2.2.2⟩, pin1 t, hD⟩
    · exact ⟨⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
          ⟨0, sR, t, kr1, kr1, prev1 t, rfl, rfl, rfl, hV.2.2.2.2.1 0 sR t kr1 kr1 (prev1 t) rfl rfl rfl⟩,
          hV.2.2.2.2.2⟩, hpin, hC⟩
    · exact ⟨hS, pin1 t, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev1 t,
          el_stR, cardEntryU_R, sealed_R, hB.1, hB.2.1, 0, sR, t, kr1, kr1, Nat.zero_le _,
          win1 t, prev1 t, rfl, rfl, rfl, hB.2.2 0 sR t kr1 kr1 (Nat.zero_le _) (win1 t) (prev1 t) rfl rfl rfl⟩
    · exact ⟨hV, hpin, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, (prev1 t), rfl,
          rfl, cardEntryU_R, sealed_R, inFc_fp, 1, win1 t, Nat.le_refl _, nb1 he, ns1 t _,
          hC1.1, 0, sR, t, kr1, kr1, kr1, sR, Nat.zero_le _, Nat.zero_lt_succ _, prev1 t,
          rfl, rfl, rfl, .done ⟨rfl, rfl⟩, endpoint1, hc, el_stR, he, hOw⟩

end Suffix

set_option maxHeartbeats 4000000 in
theorem card_v1C'_signer_reached :
    phasec_witness_type% CertiFFI.Programs.Signer.Runtime.card_v1C'_signer
      ["concl→∃k0∃ys∃ks.2→→.2→@selected:CertiFFI.Programs.Signer.Runtime.selectedOwSigner"] []
    viaGuards ["CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow"] := by
  obtain ⟨t, hc, he, hp, hs, hr⟩ := cycleResident Rat Facts.lessThanBitOff
  exact signer1 hc he hp hs hr


set_option maxHeartbeats 4000000 in
theorem card_v1C_launched_closed_reached :
    phasec_witness_type% CertiFFI.Programs.Signer.Runtime.card_v1C_launched_closed
      ["concl→∃k0∃ys∃ks.2.2→→.2→@selected:CertiFFI.Programs.Signer.Runtime.selectedOwLaunched"] []
    viaGuards ["CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow"] := by
  obtain ⟨t, hc, he, hp, hs, hr⟩ := cycleResident Rat Facts.lessThanBitOff
  exact launched1 hc he hp hs hr



/-- The launched claims' per-view fact for the witness: the pin and `LA`. -/
private def LAL (x : RealRun) (k0 : OSWitness.Linux.LinuxK) (ys : List State)
    (ks : List OSWitness.Linux.LinuxK) : Prop :=
  LaunchPin rA.vvar rA.vdso rA.fa rA.main (rA.base + BitVec.ofNat 64 SignerImage.entryOff)
    (ImageAtLaunch rA) x k0 ys ks ∧ LA x k0 ys ks

private theorem trustVPL_A2 : TrustVP rA.vvar rA.vdso rA.fa Rat DA rA.tidOf rA.main
    (SignerFootprint rA)
    (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL Facts.sealOff LAL := by
  rintro x (rfl | rfl)
  · exact ⟨_, [], [_], seqView_R, ⟨pinV_R, rfl, rfl, atBase_R _, stack_R _⟩, body_R _⟩
  · exact ⟨_, [], [_], seqView_L, ⟨pinV_L, rfl, rfl, atBase_L _, stack_L _⟩, body_L _⟩

set_option maxHeartbeats 4000000 in
theorem card_v1C_launched_closed_witness : phasec_witness_type%
    CertiFFI.Programs.Signer.Runtime.card_v1C_launched_closed
    ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2.2→.2.2", "concl→∃k0∃ys∃ks.1.2.2.2.2.1",
      "concl→∃k0∃ys∃ks.2.2→→.2"]
    ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2.2→.2.2", "concl→∃k0∃ys∃ks.1.2.2.2.2.1",
      "concl→∃k0∃ys∃ks.2.2→→.2"]
    viaGuards ["CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow"] := by
  have hB := body_R DA 0 sR _ _ _ _ _ _ _ _ _ _ _ prev_R rfl cardEntryU_R sealed_R
  have hI := imageAtLaunch_L (rA.tidOf rA.main)
  obtain ⟨k0, ys, ks, hV, ⟨hpin, rfl, rfl, hat, hstk⟩, hC⟩ :=
    card_v1C'P (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
      (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL rfl Facts.sealOff (signerFootprint_lowHalf rA) trustVPL_A2
      runL (.inr rfl)
  obtain ⟨k1, ys1, ks1, hV1, ⟨hpin1, rfl, rfl, -, -⟩, hC1⟩ :=
    card_v1C'P (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
      (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe (I := IsaWitness.Release.Export.SveV1Closed.I0) (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
      (rA.base + BitVec.ofNat 64 Facts.lessThanBitOff) rA.base imgL rfl Facts.sealOff (signerFootprint_lowHalf rA) trustVPL_A2
      runR (.inl rfl)
  have hC10 := hC1 0 sR _ _ _ _ _ _ _ _ _ _ _ _ prev_R rfl rfl cardEntryU_R sealed_R inFc_fp 0
    (inWindow0 _ _ _ _) (Nat.zero_le _) noJ0 noJ0
  have hJ := hpin sL prev_L (pinPc k0)
  obtain ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩,
    ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩ := id seqView_R
  obtain ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩ := id hV
  refine ⟨rA, [], fun _ => [], F0A, EA, imgL, trustVL_A2 _ _ _,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, body_R _⟩, ?_, ?_, ?_,
    ⟨runL, .inr rfl, _, [], [_], seqView_L, ⟨sL, prev_L, pin_L, hI⟩, body_L _⟩,
    ⟨runL, .inr rfl, _, [], [_], seqView_L, ⟨sL, prev_L, pin_L, ⟨_, seg0_mem, hI.1 _ seg0_mem⟩,
      hI.2⟩, body_L _⟩,
    ⟨runL, .inr rfl, _, [], [_], seqView_L, ⟨sL, prev_L, pin_L, ⟨_, seg0_mem, 0, by decide,
      hI.1 _ seg0_mem 0 (by decide)⟩, hI.2⟩, body_L _⟩,
    ⟨runL, .inr rfl, _, [], [_], seqView_L, ⟨sL, prev_L, pin_L, hI.1, ⟨_, seg2_mem,
      hI.2.1 _ seg2_mem⟩, hI.2.2⟩, body_L _⟩,
    ⟨runL, .inr rfl, _, [], [_], seqView_L, ⟨sL, prev_L, pin_L, hI.1, ⟨_, seg2_mem, Facts.load2Filesz,
      by decide, by decide, hI.2.1 _ seg2_mem Facts.load2Filesz (by decide) (by decide)⟩, hI.2.2⟩, body_L _⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, hB⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, hB.1 _ rfl⟩, hB.2⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R,
      ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, rseqIso_kR _ _ (kR_reg _)⟩, hB.2⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, 0, by decide,
      rseqIso_kR _ _ (kR_reg _) 0 (by decide)⟩, hB.2⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, prev_R, el_stR,
        hB.2.1 0 sR (inWindow0 _ _ _ _) prev_R el_stR⟩, hB.2.2⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, prev_R, el_stR, cardEntryS_R,
        ⟨_, inFc0, residentX_R.1 _ inFc0⟩, residentX_R.2⟩, hB.2.2⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, hB.1, ⟨0, sR, inWindow0 _ _ _ _, prev_R, el_stR, cardEntryS_R,
        residentX_R.1, ⟨0, by decide, residentX_R.2 0 (by decide)⟩⟩, hB.2.2⟩,
    ⟨runL, .inr rfl, _, [], [_], hV, hpin, hC⟩, ?_, ?_, ?_,
    ⟨runL, .inr rfl, _, [], [_], hV, ⟨sL, prev_L, pinPc _, hJ⟩, hC⟩,
    ⟨runL, .inr rfl, _, [], [_], hV, ⟨sL, prev_L, pinPc _, ⟨_, seg0_mem, hJ.1 _ seg0_mem⟩, hJ.2⟩,
      hC⟩,
    ⟨runL, .inr rfl, _, [], [_], hV, ⟨sL, prev_L, pinPc _, ⟨_, seg0_mem, 0, by decide,
      hJ.1 _ seg0_mem 0 (by decide)⟩, hJ.2⟩, hC⟩,
    ⟨runL, .inr rfl, _, [], [_], hV, ⟨sL, prev_L, pinPc _, hJ.1, ⟨_, seg2_mem,
      hJ.2.1 _ seg2_mem⟩, hJ.2.2⟩, hC⟩,
    ⟨runL, .inr rfl, _, [], [_], hV, ⟨sL, prev_L, pinPc _, hJ.1, ⟨_, seg2_mem, Facts.load2Filesz,
      by decide, by decide, hJ.2.1 _ seg2_mem Facts.load2Filesz (by decide) (by decide)⟩, hJ.2.2⟩, hC⟩,
    ⟨runR, .inl rfl, _, [], [_], hV1, hpin1, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, prev_R, rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp,
      hC1 0 sR _ _ _ _ _ _ _ _ _ _ _ _ prev_R rfl rfl cardEntryU_R sealed_R inFc_fp⟩,
    ⟨runR, .inl rfl, _, [], [_], hV1, hpin1, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, prev_R, rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, 0, inWindow0 _ _ _ _, Nat.zero_le _, noJ0, noJ0, hC10⟩,
    ⟨runR, .inl rfl, _, [], [_], hV1, hpin1, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, prev_R, rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp, 0, inWindow0 _ _ _ _, Nat.zero_le _, noJ0, noJ0,
      ⟨_, _, prev_R, rfl, hC10.1 _ _ prev_R rfl⟩, hC10.2⟩⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, atBase_R _, r13 (atBase_R _)⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩,
      pinV_R, body_R _⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, r13⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9,
        ⟨rA.stackLo, stack_R _, l10.1 _ (stack_R _)⟩, l10.2⟩,
      hi⟩⟩, hv⟩, pinV_R, body_R _⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, r13⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10.1, l10.2.1, 1, by decide, by decide,
        l10.2.2 1 (by decide) (by decide)⟩,
      hi⟩⟩, hv⟩, pinV_R, body_R _⟩
  · exact ⟨runL, .inr rfl, _, [], [_], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, hat, q13 hat⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩, hpin, hC⟩
  · exact ⟨runL, .inr rfl, _, [], [_], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, q13⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9,
        ⟨rA.stackLo, hstk, m10.1 _ hstk⟩, m10.2⟩, hi'⟩⟩, hv'⟩,
      hpin, hC⟩
  · exact ⟨runL, .inr rfl, _, [], [_], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, q13⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10.1, m10.2.1, 1, by decide, by decide,
        m10.2.2 1 (by decide) (by decide)⟩,
      hi'⟩⟩, hv'⟩, hpin, hC⟩

end Witness

end CertiFFI.Programs.Signer.Runtime.A2W
