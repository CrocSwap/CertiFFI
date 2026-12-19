/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.Claim
public import CertiFFI.Programs.Signer.Function.Card.TrustVG
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2
public import OSWitness.Deploy.V1
public import OSWitness.Standard.V1Cfg
public import CertiFFI.Programs.Signer.Spec.Interface
/-!
# CertiFFI.Programs.Signer.Runtime.IsCanonicalClaim (D2049 claim stub, concrete instance)

The type the OPEN claim `isCanonical_v1` must have (SQ-1): the Card head `CardIscV1Launched` at
* `real := Rat` (lean-sail's `instSailRealRat`, with `lawsRat`);
* `D :=` l6-prove's `signerD r path fp F₀ E` (`Proofs.CardClosed`; inlined here, as a Defs module
  does not import Proofs): `v1Deploy r.os path fp (gb10Chip F₀) (gb10Chip_agree F₀ _)
  (… v1Maintains …) E`, the v1 GB10 + Linux deployment at OSWitness 49ca3d3 (repin 4). `agree` and
  `maintains` are discharged by theorem (burn-3), so no v1Deploy parameter is a hypothesis; `path`,
  `fp`, the feature map `F₀` and the run admission `E` are data;
* `F := iscF r`: the caller-visible memory at an entry (SQ-2): the protected image, the
  argument's object block `[x0, x0 + 72)`, and the caller's stack `[sp0, stackHi)`, all low-half;
* `depth := iscDepth` (card-gen recomputes it from the callee frames, D2059 (3));
* the launch pin `entryPC := r.base + e_entry`, `AtLaunch := ImageAtLaunch r`.
Premises (hypotheses; their premises.tsv rows come with contract C, Doug D2087):
* `iscTrust`: ONE `TrustVGP` (the TrustV family, Doug 00:14Z), whose single trusted view covers
  isCanonical's own entries (`IscE`: `iscEntry`, per-entry `F := iscFv`, `iscSys`) and the inner
  lessThanBit entries (`LtbEntry`: `CardEntryU`, `InFc`, `CardEntryS ∧ ResidentX`). It carries the
  launch pin `LaunchPin … (r.base + e_entry) (ImageAtLaunch r)` in the same view (burn-3 fix (1),
  in place of the retired D-SIGNERLAUNCH). It is to be re-stated as an instance of the
  program-independent contract C (D2087), not landed as a per-program TrustV row;
* `leanHeapPremiseM2` (D-LEANHEAP): the allocator and free contracts.

Model binders (Doug D2070): the eventual proof `T` takes NONE of the card kit's model facts as
hypotheses; each is discharged inside `T` by a landed closed term, so the stub type carries no
model premise and needs no model-premise row (the open set is empty). At the closed instance
`I := SveV1Closed.I0`, `hI := SveV1Closed.hI0` (`CertiFFI.Card.Rules.Release.Export.SveV1Closed`, `SVC`):
* the 44 class binders of lessThanBit's card: `SVC.s3V2Top_Facts`, `s3V2Top_Leaves`,
  `missingSysValid`, `modelFacts_ForArch`, `modelFacts_Kit_Memory_Security`,
  `modelFacts_Add_PairReads`, `modelFacts_Model_EndOfDecode`, `modelFacts_Model_LocFrame_Restore`,
  `step_StepFacts`, `step_S3ExecSet`, `step_S3ExecChain`, `step_S3MemHelpers`, `step_S3SyncEnd`,
  `step_S3Undef`, `step_UserEndFrame`, `arch_S3Fetch`, `arch_S3Interrupt`, `arch_S3ProfileOff`,
  `arch_Fetch_Receipt_Lo32_Open`, `arch_ArchFacts_Fetch_{FetchWord,FetchTransport,FetchControl}`,
  `arch_ArchFacts_Translate`, `arch_ArchFacts_Translate_{PropsWalk,WpDet}`,
  `arch_ArchFacts_Translate_L2_{TopAddr,TopFull,TopFrame,Loop,Pre,AFDB,Igp,S1Top,Tail}`,
  `arch_ArchFacts_Exception_{RestoreAlg,RestoreCompose,RestoreComposeMono,AbortHandoff_Part1,
  EntryCatchRuns,EntryIesbObserved,EntryInterruptRoutes,IntHookEl0}`,
  `arch_ArchFacts_Debug_{Config,Off_Pmu}`;
* `hCL`: `IsaWitness.Export.C2.cfgAtControlLocal` (module `ModelIface.Step.Export.C2`);
* `hS4`: `IsaWitness.Export.S4.s4_fetchInstr` (module `ModelIface.Arch.Export.S4`);
* `hP`: `⟨IsaWitness.Export.CallNoSee.primNoSee_call
  IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩`;
* `hClean` / `hDraws`: `CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean` / `canon_drawsSafe`.
The frame card's three further classes (`Model.Regime`, `Model.SimdAccess`, `IgpCongr`) are named
by IsaWitness `sveb/closed-3` (landed, 9c578ba56).
-/
@[expose] public section
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi OSWitness.Standard OSWitness.Machine
  OSWitness.Contract OSWitness.Deploy
open CertiFFI.Card.Runtime
open IsaWitness.Std (State)

namespace CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false

local notation "VA" => OSWitness.Machine.VA

/-- The caller-visible memory at an isCanonical entry with user side `u0` (SQ-2): low-half bytes of
the protected image, of the argument object `[x0, x0 + 72)`, or of the caller stack
`[sp0, stackHi)`. -/
def iscF (r : LaunchRecord) (u0 : UserSide) (va : VA) : Prop :=
  va.getLsbD 55 = false ∧
    ((Lof r).image va ∨ InRange ((CertiFFI.Card.OS.Standard.abiView u0).gpr 0) 72 va ∨
      ((CertiFFI.Card.OS.Standard.abiView u0).sp.toNat ≤ va.toNat ∧ va.toNat < r.stackHi.toNat))

/-- `iscF` from the entry data: the argument object `pa` and the entry SP `sp0`. -/
def iscFv (r : LaunchRecord) (pa sp0 : VA) (va : VA) : Prop :=
  va.getLsbD 55 = false ∧
    ((Lof r).image va ∨ InRange pa 72 va ∨ (sp0.toNat ≤ va.toNat ∧ va.toNat < r.stackHi.toNat))

/-- `Words.lessThanBit` (the inner call's target; generated `Facts` name, Doug D2177). -/
def ltbOff : VA := BitVec.ofNat 64 Facts.lessThanBitOff

/-- The argument type: the signer's `Scalar` (eight `UInt64` limbs, Montgomery form). -/
abbrev Scalar := CertiFFI.Programs.Signer.Spec.Secp256k1.Scalar

/-- The limbs of `a` as 64-bit words, `l0` first: the object's fields at offsets 8, 16, ..., 64. -/
def iscLimbs (a : Scalar) : List (BitVec 64) :=
  [a.l0.toBitVec, a.l1.toBitVec, a.l2.toBitVec, a.l3.toBitVec, a.l4.toBitVec, a.l5.toBitVec,
    a.l6.toBitVec, a.l7.toBitVec]

/-- The low 8 bits of `X0` at return: Lean's `Scalar.isCanonical a` as an unboxed `Bool`
(`uint8_t` in `W0`, AAPCS64; Doug D2059 (2)). -/
def iscRes (a : Scalar) : BitVec 8 := if a.isCanonical then 1#8 else 0#8

/-- The seal marker's offset (D-SEALMARK): the return address of the post-seal `bl` to sign. -/
def sealOff : Nat := Facts.sealOff

/-- lessThanBit's pinned code image: its `Facts.lessThanBitSize` bytes at image offset
`Facts.lessThanBitOff` (reviewer-3 N1: the premise is about this one image, not a quantified
one). -/
def ltbImg : Image := ⟨Facts.lessThanBitOff, Facts.lessThanBitSize,
  CertiFFI.Programs.Signer.Function.Card.LessThanBit.codeBytes⟩

/-- **The deployment premise of the isCanonical claim**: one `TrustVGP` over isCanonical's
entries and the inner lessThanBit entries, with the launch pin in the same view. It SUBSUMES
lessThanBit's `TrustV`/`TrustVL` for the inner calls inside isCanonical windows, so the claim does
not also cite lessThanBit's premise: the inner call is covered once, in this view
(reviewer-3 N2). -/
def iscTrust (r : LaunchRecord) (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints r.os) : Prop :=
  CertiFFI.Programs.Signer.Function.Card.TrustVG.TrustVGP r.vvar r.vdso r.fa real D r.tidOf r.main r.base sealOff
    (E := CertiFFI.Programs.Signer.Function.Card.IsCanonical.IscE Scalar ⊕ CertiFFI.Programs.Signer.Function.Card.TrustVG.LtbEntry)
    (Sum.elim (CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscEntry iscLimbs (r.base + isCanonicalOff))
      (CertiFFI.Programs.Signer.Function.Card.TrustVG.ltbEntry (r.base + ltbOff) r.base ltbImg))
    (Sum.elim (fun e => e.ret) (fun e => e.2.2.2.2.2.2.2.2.2.2))
    (Sum.elim (fun e => iscFv r e.pa e.sp0)
      (fun e => CertiFFI.Programs.Signer.Function.Card.LessThanBit.InFc (r.base + ltbOff) e.2.2.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.2.2.1))
    (Sum.elim (CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscSys (r.base + isCanonicalOff))
      (CertiFFI.Programs.Signer.Function.Card.TrustVG.ltbSys (r.base + ltbOff)))
    (CertiFFI.Programs.Signer.Function.Card.LessThanBit.LaunchPin r.vvar r.vdso r.fa r.main
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r))

/-- The stack scratch below the entry SP: isCanonical's own frame (`stp x29, x30, [sp, #-64]!`)
plus the allocator tree's bound K (D-ALLOCSTACK). Card-gen recomputes it (D2059 (3)). -/
def iscDepth : Nat := 64 + 8192

/-- **The type of the OPEN claim `isCanonical_v1`** (D2049 item 1, concrete instance). -/
def IsCanonicalV1Type : Prop :=
  ∀ (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop),
    iscTrust r Rat
      (OSWitness.Deploy.V1.v1Deploy r.os path fp (OSWitness.Standard.V1Cfg.gb10Chip F₀)
        (OSWitness.Standard.V1Cfg.gb10Chip_agree F₀ _)
        (fun _ _ _ hR hQ hC hE => OSWitness.Standard.V1Cfg.v1Maintains hR hQ hC hE) E) →
    leanHeapPremiseM2 r Rat
      (OSWitness.Deploy.V1.v1Deploy r.os path fp (OSWitness.Standard.V1Cfg.gb10Chip F₀)
        (OSWitness.Standard.V1Cfg.gb10Chip_agree F₀ _)
        (fun _ _ _ hR hQ hC hE => OSWitness.Standard.V1Cfg.v1Maintains hR hQ hC hE) E) →
    CertiFFI.Programs.Signer.Function.Card.IsCanonical.CardIscV1Launched Rat r.vvar r.vdso r.fa
      (OSWitness.Deploy.V1.v1Deploy r.os path fp (OSWitness.Standard.V1Cfg.gb10Chip F₀)
        (OSWitness.Standard.V1Cfg.gb10Chip_agree F₀ _)
        (fun _ _ _ hR hQ hC hE => OSWitness.Standard.V1Cfg.v1Maintains hR hQ hC hE) E)
      r.tidOf r.main iscLimbs iscRes (iscF r)
      (r.base + isCanonicalOff) r.base sealOff iscDepth 0x68 40
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r)

end CertiFFI.Programs.Signer.Runtime
