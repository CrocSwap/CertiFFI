/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVUser
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSystem
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVResident
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSeal
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSeq
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVWindow
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVBody
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVDefs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVLaunch
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVFootprint
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.View
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Rebuild
public import CertiFFI.Card.OS.Standard.V1Abi
public import OSWitness.Standard.Statements
public import OSWitness.Standard.V1CallLinuxA
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvQuiet
public import CertiFFI.Card.OS.Standard.V1CallStep
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustV

**TrustV** (Doug, 2026-12-16, choice B; l6-prove): the trusted sequential view, strengthened at the
card's entry states. Definitions only; a `deployment-premise` row (constant `TrustV`).

* `CardEntryU`: the user-side entry facts on `OSWitness.Standard.abiView u` (the caller's `BL` at
  `base`: x0/x1 the objects, x30 the return, the image's code, the objects' limbs, bounds,
  `BTYPE = 0`, `IL = 0`). They are about the user side, so they transfer from the run's user side
  to the view's (`ys.map userSide = (x.states main).map userSide`).
* `CardEntryS`: the system-side entry facts of the VIEW state, read at the cycle start
  `seeReset s`: the walk facts on the card's ranges (Doug's conditional form: readable →
  `NormalLeaf`; `FetchBacked`; the global `ReadDescDisjoint`), the host configuration (D-VHE),
  the kernel-maintained configuration, chip facts, model constants, the fetch configuration, and
  `BTypeNext = 0`. Properties only (no register value is pinned, so a resume's TTBR/ASID change is
  irrelevant). Every field reads EL1-and-up state, ID registers, model constants or memory, except
  `TSTATE` (TSTART/TTEST UNDEFINED at EL0 on GB10), `PSTATE.IL` (user side) and `PSTATE.SS`.
* `TrustV` (Doug: window form, LinuxQuiet at entry; OwnStepW for the env endpoints): every
  execution of the Linux deployment has a v1 sequential view (ONE existential, `SeqViewV1Data`) such
  that for every POST-SEAL card entry, i.e. an EL0 view state `s0` at index `i0` whose user side
  satisfies `CardEntryU` and `Sealed` (the frame chain holds the post-seal sign call's record,
  so `mlockall`, the signal mask, `PR_SET_DUMPABLE` and seccomp are done; Doug A1, after the fresh
  review's HIGH-1: pre-seal calls are not mlocked or quiet):
  - the entry kernel state is quiet (`LinuxQuiet` at `ks[i0]`) and its registered rseq_cs field is
    isolated (`RseqCsIsolated`: no vvar byte, sync location or other thread's footprint; a static
    layout fact, D-RSEQ; Doug (a): trusted once here, carried by the join);
  - every EL0 view state in the card window (from `i0` until the first `CardReturned`, the EL0 state
    at the return address) satisfies `CardEntryS` with the ranges fixed by `s0`, and the card's
    bytes are resident there (`ResidentX`: R1, folded in; a user-side fact, so it is the run's by
    `hys`);
  - every own step in the window is witnessed with an env chain `k, s ⇝ kp, p` whose endpoint, when
    at EL0, satisfies `CardEntryS`, has the card's bytes resident (`ViewKept` keeps content only
    through the stored fallback, not readability) and keeps the view on `F` from `s` (`ViewKept`,
    `OwnStepW`). Quietness at the endpoint is NOT assumed: `quiet_envChain` proves it from the
    spine3 env laws and `RseqCsIsolated`.
    `p` is not a view state, so neither the run nor the window clause reaches it.
  The EL = 0 guards matter: at an EL ≠ 0 view state the user side is the saved context (PC := ELR),
  so an IRQ entry right after the `BL` would otherwise satisfy `CardEntryU` (reviewer-2).
* `trustV_seqView`: `TrustV` gives `SeqViewV1` for the same view (`ownStepW_own` forgets `P`).
-/
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard
open OSWitness.Deploy

theorem ownStepW_own {O : OSContract} {P : O.K → State → O.K → State → Prop} {real : Type}
    [SailReal real]
    {D : DeploymentConstraints O} {tid : O.Tid} {k k' : O.K} {s s' : State}
    (h : OwnStepW O P real D tid k s k' s') : OwnStep O real D tid k s k' s' := by
  obtain ⟨kp, p, he, -, h⟩ := h
  exact ⟨kp, p, he, h⟩

theorem trustVP_of_trustV {vvar vdso : OSWitness.Machine.VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {real : Type}
    [SailReal real] {D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main : Nat} {F : OSWitness.Machine.VA → Prop} {base lb : BitVec 64}
    {img : Image} {sealOff : Nat}
    (h : TrustV vvar vdso fa real D tidOf main F base lb img sealOff) :
    TrustVP vvar vdso fa real D tidOf main F base lb img sealOff (fun _ _ _ _ => True) :=
  fun x hx =>
  let ⟨k0, ys, ks, hV, hT⟩ := h x hx
  ⟨k0, ys, ks, hV, trivial, hT⟩

theorem trustV_of_trustVP {vvar vdso : OSWitness.Machine.VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {real : Type}
    [SailReal real] {D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main : Nat} {F : OSWitness.Machine.VA → Prop} {base lb : BitVec 64}
    {img : Image} {sealOff : Nat}
    {L : RealRun → OSWitness.Linux.LinuxK → List State → List OSWitness.Linux.LinuxK → Prop}
    (h : TrustVP vvar vdso fa real D tidOf main F base lb img sealOff L) :
    TrustV vvar vdso fa real D tidOf main F base lb img sealOff := fun x hx =>
  let ⟨k0, ys, ks, hV, _, hT⟩ := h x hx
  ⟨k0, ys, ks, hV, hT⟩

/-- `TrustV` gives `SeqViewV1` for the same view `ys` (reviewer-2 (4)): the join's interface is
unchanged. -/
theorem trustV_seqView {vvar vdso : OSWitness.Machine.VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {real : Type}
    [SailReal real] {D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main : Nat} {F : OSWitness.Machine.VA → Prop} {base lb : BitVec 64}
    {img : Image} {sealOff : Nat}
    (h : TrustV vvar vdso fa real D tidOf main F base lb img sealOff) (x : RealRun)
    (hx : D.Executes x) :
    SeqViewV1 (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x := by
  obtain ⟨k0, ys, ks, ⟨hL, hys, hlen, hk0, hstep, hout⟩, -⟩ := h x hx
  exact ⟨k0, ys, ks, hL, hys, hlen, hk0, hstep, hout⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
