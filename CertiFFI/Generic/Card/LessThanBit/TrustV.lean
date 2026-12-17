/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.View
public import CertiFFI.Generic.Card.LessThanBit.Rebuild
public import OSWitness.Standard.V1Abi
public import OSWitness.Standard.Statements
public import OSWitness.Standard.V1CallLinuxA
public import CertiFFI.Generic.Card.LessThanBit.EnvQuiet
public import OSWitness.Standard.V1CallStep
/-!
# CertiFFI.Generic.Card.LessThanBit.TrustV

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
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard
open OSWitness.Deploy

/-- The user-side entry facts (on the run's user side; the caller's `BL` to `base`). -/
structure CardEntryU (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base pa pb ret lb : BitVec 64)
    (img : Image)
    (u : UserSide) : Prop where
  pc : (abiView u).pc = base
  x0 : (abiView u).gpr 0 = pa
  x1 : (abiView u).gpr 1 = pb
  x30 : (abiView u).gpr 30 = ret
  retOut : ret ≠ base
  /-- The return address is outside the line and a user address (the caller's `x30`). -/
  retLine : ¬ IsaWitness.Release.Export.SvebM1b.InLine base 35 ret
  retLow : ret.toNat < 2 ^ 55
  code : CodeAt (abiView u) lb img
  codeIs : img.code = codeBytes
  start : img.start lb = base
  objA : ∀ i < 4,
    read64 (abiView u) (addr pa (8 + 8 * i)) = some ([a0, a1, a2, a3].getD i 0)
  objB : ∀ i < 4,
    read64 (abiView u) (addr pb (8 + 8 * i)) = some ([b0, b1, b2, b3].getD i 0)
  boundA : pa.toNat + 40 ≤ 2 ^ 55
  boundB : pb.toNat + 40 ≤ 2 ^ 55
  boundBase : base.toNat + 140 ≤ 2 ^ 55
  align : base.toNat % 4 = 0
  btype : u.regs.btype = 0#2
  il : u.regs.il = 0#1

/-- The system-side entry facts of a view state (ranges from the user side: `base`, `pa`, `pb`). -/
structure CardEntryS (base pa pb : BitVec 64) (s : State) : Prop where
  rdd : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)
  leafA : ∀ i < 32, (Translate.el0ReadByte? (seeReset s) (pa + 8 + BitVec.ofNat 64 i)).isSome →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pa + 8 + BitVec.ofNat 64 i)
  leafB : ∀ i < 32, (Translate.el0ReadByte? (seeReset s) (pb + 8 + BitVec.ofNat 64 i)).isSome →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pb + 8 + BitVec.ofNat 64 i)
  walks : FetchBacked base (seeReset s)
  host : HostCfg (seeReset s)
  chip : IsaWitness.Std.Release.ChipPremises (seeReset s)
  os : IsaWitness.Std.Release.OsMaintainedPremises (seeReset s)
  run : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset s)
  cfgScope : IsaWitness.Std.Cycle.Proof.CfgScope (seeReset s)
  emu : ModelEmulatorOff (seeReset s)
  user : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s)
  cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
    Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56
  btypeNext : Register.BTypeNext.get (seeReset s).regs = 0#2
  /-- Chip configuration (Doug 22:40Z, hardware fact like `chip`): FEAT_DIT and FEAT_SSBS are
  implemented (both gb10 cores, `GB10Data`; decided in `LessThanBitFrame.gb10_dit_ssbs`). Used for
  DIT/SSBS across interrupt + resume (the entry saves them in SPSR only if implemented). -/
  feat : featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true
  /-- Chip configuration (Doug D2404 (a), CT0 condition (A)): FEAT_NV2, FEAT_GCS and
  FEAT_PMUv3_ICNTR are not implemented (both gb10 cores, `GB10Data`; `gb10_feat_off`). -/
  featOff : featureAt s.regs .FEAT_NV2 = false ∧ featureAt s.regs .FEAT_GCS = false ∧
    featureAt s.regs .FEAT_PMUv3_ICNTR = false
  /-- Model constant (Doug D2404 (a)): the model's TLB is disabled (`ModelTlbDisabled`), beside
  `emu` (`IsaWitness.Std.Cycle.ModelTlbDisabled s`, unfolded so the card vocabulary does not grow). -/
  tlb : Register.__tlb_enabled.get s.regs = false
  /-- A64 at the cycle start (Doug D2404 (a)): the last decoded encoding is not T16. On gb10 no core
  implements AArch32 at EL0 (`FEAT_AA32EL0 = false`, `GB10Data`) or above (`ChipPremises`), so no
  T16 encoding is ever decoded. -/
  a64 : s.regs.«__ThisInstrEnc» ≠ .__T16

/-- The data of a v1 sequential view (`SeqViewV1`'s body, for one existential). -/
def SeqViewV1Data (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tidOf : Nat → O.Tid) (main : Nat) (x : RealRun) (k0 : O.K) (ys : List State)
    (ks : List O.K) : Prop :=
  LaunchK O tidOf main x k0 ∧ ys.map userSide = (x.states main).map userSide ∧
    ks.length = ys.length + 1 ∧ ks[0]? = some k0 ∧
    (∀ i s s' k k', prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
      ks[i + 1]? = some k' → OwnStep O real D (tidOf main) k s k' s') ∧
    (∃ kl sl kf p, ks[ys.length]? = some kl ∧ prevState x main ys ys.length = some sl ∧
      EnvChain O D (tidOf main) kl sl kf p ∧ O.Output kf = x.output)

section Resident
open IsaWitness.Std.Translate (el0ReadByte? el0FetchPA?)

/-- The card's code and data bytes (the VAs `Fc`). -/
def InFc (base pa pb : BitVec 64) (va : BitVec 64) : Prop :=
  (∃ j, j < 140 ∧ va = base + BitVec.ofNat 64 j) ∨
    (∃ i, i < 32 ∧ (va = pa + 8 + BitVec.ofNat 64 i ∨ va = pb + 8 + BitVec.ofNat 64 i))

/-- **R1's residency, in view form.** Every byte of `Fc` is EL0-readable at `s'`, and every code
byte is EL0-fetchable. (The PA is free: a completed migration is allowed.) -/
def ResidentX (base pa pb : BitVec 64) (s' : State) : Prop :=
  (∀ va, InFc base pa pb va → (el0ReadByte? s' va).isSome) ∧
    ∀ j, j < 140 → (el0FetchPA? s' (base + BitVec.ofNat 64 j)).isSome

end Resident

/-- The signer has sealed (Doug A1, a frame-record marker): the frame-pointer chain from `x29`
reaches a frame record whose saved LR is `lb + sealOff`. For the signer, `sealOff = Facts.sealOff`,
the return address of the post-seal `bl` to sign at `Facts.cardCallOff`: never materialised, stored or
branched to except by that `bl`, after `seccomp` returned (runtime-arch, seal-marker-2026-12-16).
A user-side fact, so it is the run's (by `hys`). It is a frame RECORD on the chain, not just "some
stack word": random pre-seal stack bytes could equal the value. -/
def Sealed (lb : BitVec 64) (sealOff : Nat) (u : UserSide) : Prop :=
  ∃ fps : List (BitVec 64), fps.head? = some ((abiView u).gpr 29) ∧
    (∀ i fp fp', fps[i]? = some fp → fps[i + 1]? = some fp' → read64 (abiView u) fp = some fp') ∧
    ∃ fp, fps.getLast? = some fp ∧ read64 (abiView u) (addr fp 8) = some (addr lb sealOff)

/-- An own step whose env chain `k, s ⇝ kp, p` satisfies `P k s kp p` (`OwnStep`'s arms,
verbatim). -/
def OwnStepW (O : OSContract) (P : O.K → State → O.K → State → Prop) (real : Type)
    [SailReal real]
    (D : DeploymentConstraints O) (tid : O.Tid) (k : O.K) (s : State) (k' : O.K) (s' : State) :
    Prop :=
  ∃ kp p, EnvChain O D tid k s kp p ∧ P k s kp p ∧
    ((SailCycleV42 real p s' ∧ p.regs.PSTATE.EL = 0#2 ∧ s'.regs.PSTATE.EL = 0#2 ∧ k' = kp) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.resume s' tid k')) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.block k') ∧ s' = t) ∨
     (p.regs.PSTATE.EL ≠ 0#2 ∧ ∃ r, O.threads.saved kp tid = some r ∧
       ((∃ r', WakeRegs r r' ∧
          O.ReturnAs ⟨r', (userSide p).map, (userSide p).mem⟩ kp tid (.resume s' tid k')) ∨
        (s' = p ∧ k' = kp))))

theorem ownStepW_own {O : OSContract} {P : O.K → State → O.K → State → Prop} {real : Type}
    [SailReal real]
    {D : DeploymentConstraints O} {tid : O.Tid} {k k' : O.K} {s s' : State}
    (h : OwnStepW O P real D tid k s k' s') : OwnStep O real D tid k s k' s' := by
  obtain ⟨kp, p, he, -, h⟩ := h
  exact ⟨kp, p, he, h⟩

/-- The card has returned: an EL0 state at the return address. -/
def CardReturned (ret : BitVec 64) (s : State) : Prop :=
  s.regs.PSTATE.EL = 0#2 ∧ s.regs._PC = ret

/-- Index `i` is in the card window opened at `i0`: no return at any view state in `[i0, i)`. -/
def InWindow (x : RealRun) (main : Nat) (ys : List State) (i0 : Nat) (ret : BitVec 64) (i : Nat) :
    Prop :=
  i0 ≤ i ∧ ∀ j sj, i0 ≤ j → j < i → prevState x main ys j = some sj → ¬ CardReturned ret sj

/-- `TrustV`'s per-view body: at every card entry of the view `ys`/`ks` of run `x`, the entry
conditions, the window conditions and the own-step law (Doug B). -/
abbrev TrustVBody (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : OSWitness.Machine.VA → Prop) (base lb : BitVec 64)
    (img : Image) (sealOff : Nat)
    (x : RealRun) (ys : List State) (ks : List OSWitness.Linux.LinuxK) : Prop :=
    ∀ (i0 : Nat) (s0 : State) (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : BitVec 64),
      prevState x main ys i0 = some s0 → s0.regs.PSTATE.EL = 0#2 →
      CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s0) →
      Sealed lb sealOff (userSide s0) →
      (∀ k, ks[i0]? = some k → LinuxQuiet (tidOf main) F k (userSide s0) ∧
        RseqCsIsolated (tidOf main) k) ∧
      (∀ i s, InWindow x main ys i0 ret i → prevState x main ys i = some s →
        s.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb s ∧ ResidentX base pa pb s) ∧
      (∀ i s s' k k', i0 ≤ i → InWindow x main ys i0 ret (i + 1) →
        prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
        ks[i + 1]? = some k' →
        OwnStepW (OSWitness.Linux.linuxOS vvar vdso fa)
          (fun k s kp p => p.regs.PSTATE.EL = 0#2 →
            CardEntryS base pa pb p ∧ ResidentX base pa pb p ∧
            ViewKept (OSWitness.Linux.linuxOS vvar vdso fa) F k (userSide s) kp (userSide p))
          real D (tidOf main) k s k' s')

/-- **TrustV** (Doug B: window form, LinuxQuiet at entry, OwnStepW). -/
def TrustV (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : OSWitness.Machine.VA → Prop) (base lb : BitVec 64)
    (img : Image) (sealOff : Nat) : Prop :=
  ∀ x, D.Executes x → ∃ (k0 : OSWitness.Linux.LinuxK) (ys : List State)
      (ks : List OSWitness.Linux.LinuxK),
    SeqViewV1Data (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧
    TrustVBody vvar vdso fa real D tidOf main F base lb img sealOff x ys ks

/-- `TrustV` with a further per-view fact `L` on the SAME trusted view (one `∃`; burn-3 FAIL
00:15Z fix (1): a binding such as the launch image must not be stated over every view). -/
def TrustVP (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : OSWitness.Machine.VA → Prop) (base lb : BitVec 64)
    (img : Image) (sealOff : Nat)
    (L : RealRun → OSWitness.Linux.LinuxK → List State → List OSWitness.Linux.LinuxK →
      Prop) : Prop :=
  ∀ x, D.Executes x → ∃ (k0 : OSWitness.Linux.LinuxK) (ys : List State)
      (ks : List OSWitness.Linux.LinuxK),
    SeqViewV1Data (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧
    L x k0 ys ks ∧ TrustVBody vvar vdso fa real D tidOf main F base lb img sealOff x ys ks

/-- The launch pin on a view: if the run's launch PC is `entryPC`, its launch state (view index 0,
kernel record `k0`) satisfies `AtLaunch` (signer: `ImageAtLaunch r`). -/
def LaunchPin (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (main : Nat)
    (entryPC : OSWitness.Machine.VA) (AtLaunch : OSWitness.Linux.LinuxK → State → Prop)
    (x : RealRun) (k0 : OSWitness.Linux.LinuxK) (ys : List State)
    (_ks : List OSWitness.Linux.LinuxK) : Prop :=
  ∀ s0, prevState x main ys 0 = some s0 →
    (OSWitness.Standard.Call.callProj (OSWitness.Linux.linuxOS vvar vdso fa)
      (.running k0 s0)).pc = entryPC → AtLaunch k0 s0

/-- **TrustVL** (fix (1), Doug): `TrustV` with the launch image binding INSIDE its trusted view:
the view `TrustV` asserts also pins the launch state (`LaunchPin … entryPC AtLaunch`). True of the
real run: the view whose `k0.stored` holds the file bytes of non-resident image pages. The pin is
forced for every image byte the run fetches or reads: a resolved fault keeps content (OSW
`Contract/Event.lean:162-164`, `FaultEvent .resolved`, with `content = u.mem <|> stored`,
`Contract/SpaceDefs.lean:27`), and the file is unmodified during the run (D-IMAGEUNMOD). -/
abbrev TrustVL (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : OSWitness.Machine.VA → Prop) (base lb : BitVec 64)
    (img : Image) (sealOff : Nat)
    (entryPC : OSWitness.Machine.VA) (AtLaunch : OSWitness.Linux.LinuxK → State → Prop) : Prop :=
  TrustVP vvar vdso fa real D tidOf main F base lb img sealOff
    (LaunchPin vvar vdso fa main entryPC AtLaunch)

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

end CertiFFI.Generic.Card.LessThanBit
