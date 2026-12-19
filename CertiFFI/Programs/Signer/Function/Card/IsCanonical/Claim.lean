/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustV
public import CertiFFI.Card.CardFrame
public import CertiFFI.Card.OS.Standard.V1Join
public import CertiFFI.Card.OS.Standard.V1CallStep
-- The concrete Sail instance (`real := Rat`) for the Programs-layer claim type; C-card G1: only a
-- Card module imports an ISA root (card-interface.tsv defs row, boss relock SQ-5).
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat
/-!
# CertiFFI.Programs.Signer.Function.Card.IsCanonical.Claim (D2049 claim stub, sve-byte)

The headline statement of the signer's compiled `Scalar.isCanonical` (the pinned image's `isCanonicalOff`,
57 words, 228 bytes; calls `lean_alloc_small_object_core`, `Words.lessThanBit`,
`lean_free_object`, `lean_dec_ref_cold`), written BEFORE its proof (Doug D2049 item 1). A
statement def only: no theorem concludes it yet (OPEN row with contract C, D2087). The shape follows
`CardLtbV1Launched` (`LessThanBitCite`), with three differences:

* the body is OBSERVABLE only: no card-internal invariant (lessThanBit's `BodyXV`). At a boundary
  of the window the statement says nothing unless the card has returned. ONE window for the whole
  function (Doug D2059 (1)): each `BL` is covered inside the proof by citing the callee's
  contract (the lessThanBit card; the allocator, free and dec_ref through D-LEANHEAP and the
  callee contracts), with no per-call claim row;
* at a return (either RET: word 14, the fast reject, or word 52, the full path; D2059 (4)) the low
  8 bits of `X0` are Lean's `Scalar.isCanonical a` as an unboxed `Bool` (D2059 (2): `uint8_t` in
  `W0`). Stronger register facts are extras, not part of the claim;
* the argument is a value `a : A` with eight 64-bit limbs `limbs a`, read at `[x0 + 8, x0 + 72)`
  (header 8, then `l0..l7`), and the result is the SPEC's `res a`, not the compiled flow. `A`,
  `limbs` and `res` are parameters (C-generic: a framework module names no program constant); the
  concrete instance takes `A := Scalar` and `res a := Scalar.isCanonical a` as an unboxed `Bool`;
* writes (D2059 (3)): the caller memory `F` is unchanged at return, apart from the stack scratch of
  `depth` bytes below the entry SP. Every own cycle of the function's OWN code (PC in its 228
  bytes) writes only the stack scratch or an object freshly allocated in this window (`Fresh`:
  the `sz`-byte block in `X0` at a window state at the allocator call's return address
  `base + allocRet`). Cycles inside a callee are bounded by that callee's contract, cited in the
  proof (D2059 (1)), not by this statement. `depth` is computed by card-gen from the callee
  frames.

**Stated v1 limitation** (Doug, 00:14Z): writes beyond the own stack frame and the fresh objects
happen only inside the runtime callees, and are bounded only by their cited contracts. The
allocator's private state lives inside D-LEANHEAP's existential heap model, which this statement
cannot name. So the frame at return covers `F` (in the concrete instance: the protected image, the
argument object and the caller stack), but NOT the caller's other live heap objects.

`F u0` is the caller-visible memory at the entry with user side `u0` (per entry: the argument
block is a heap object, and the heap's free memory, where the fresh objects go, is not in it).

Every instance fact (the deployment `D`, the Sail instance `real`, `F`, `depth`, the launch pin
`entryPC`/`AtLaunch`) is a parameter here. The CONCRETE instance (GB10 + Linux `v1Deploy`,
`real := Rat`, the whole-image launch pin `ImageAtLaunch`) needs the signer image and the heap
layout. Those live in `CertiFFI.Programs.Signer.Function` (lane rank 1), so this Card module
cannot import them. The concrete type sits one layer up, as
`CertiFFI.Programs.Signer.Runtime.IsCanonicalV1Type` (SQ-1, boss-approved 00:10Z).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open OSWitness.Standard CertiFFI.Card.OS.Standard.V1Join
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (Sealed InWindow CardReturned)


namespace CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Card.Execution.Assumptions
set_option autoImplicit false

/-! The argument type `A`, its limbs (`l0` first: the object's fields at offsets 8, 16, ..., 64)
and the spec result (the low 8 bits of `X0` at return, `uint8_t` in `W0`, AAPCS64; Doug D2059 (2))
are parameters. -/
variable {A : Type}

/-- The argument block `[pa + 8, pa + 72)`: the bytes isCanonical reads. -/
def ArgBlock (pa : OSWitness.Machine.VA) (va : OSWitness.Machine.VA) : Prop := ∃ j, j < 64 ∧ va = pa + 8 + BitVec.ofNat 64 j

/-- The bytes of the objects freshly allocated in the window from `i0` up to (not including) `j`:
the `sz`-byte block in `X0` at each window state at the allocator call's return address
`base + allocRet` (isCanonical: one call, `allocRet = 0x68`, `sz = 40`). -/
def Fresh (x : RealRun) (main : Nat) (ys : List State) (base : OSWitness.Machine.VA) (allocRet sz i0 j : Nat)
    (va : OSWitness.Machine.VA) : Prop :=
  ∃ m sm, i0 ≤ m ∧ m < j ∧ prevState x main ys m = some sm ∧
    sm.regs._PC = base + BitVec.ofNat 64 allocRet ∧
    ∃ o, o < sz ∧ va = sm.regs.gpr[0] + BitVec.ofNat 64 o

/-- The user-side entry facts: the caller's `BL` to `base` with `x0` the object of `a`. -/
structure EntryU (limbs : A → List (BitVec 64)) (a : A) (base pa ret : BitVec 64) (u : UserSide) :
    Prop where
  pc : (CertiFFI.Card.OS.Standard.abiView u).pc = base
  x0 : (CertiFFI.Card.OS.Standard.abiView u).gpr 0 = pa
  x30 : (CertiFFI.Card.OS.Standard.abiView u).gpr 30 = ret
  /-- The return address is a user address outside the function's 228 bytes. -/
  retOut : ∀ j, j < 228 → ret ≠ base + BitVec.ofNat 64 j
  retLow : ret.toNat < 2 ^ 55
  obj : ∀ i < 8, read64 (CertiFFI.Card.OS.Standard.abiView u) (addr pa (8 + 8 * i)) = some ((limbs a).getD i 0)
  bound : pa.toNat + 72 ≤ 2 ^ 55
  boundBase : base.toNat + 228 ≤ 2 ^ 55
  align : base.toNat % 4 = 0
  btype : u.regs.btype = 0#2
  il : u.regs.il = 0#1
  /-- AAPCS64: SP is 16-byte aligned at a public call (reviewer-3 S1). -/
  spAlign : (CertiFFI.Card.OS.Standard.abiView u).sp.toNat % 16 = 0

/-- The function's 57 code words are fetch-backed at `u`: every translation-walk read for a fetch
of word `j` reads backed, non-MMIO memory (lessThanBit's `FetchBacked`, over 57 words). -/
def FetchBacked57 (base : BitVec 64) (u : State) : Prop :=
  ∀ j, j < 57 → ∀ c, Translate.cfgAt u (base + BitVec.ofNat 64 (4 * j)) = some c →
    ∀ a ∈ (Translate.translate c (Translate.memOf u) fetchAccess
      (base + BitVec.ofNat 64 (4 * j))).reads, ∀ i, i < 8 →
        (u.mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false

/-- The system-side facts at an EL0 state `s` of an isCanonical window (`TrustVG`'s `Sys`; the
fields of lessThanBit's `CardEntryS`, over isCanonical's code and its argument block). -/
structure EntryS (base pa : BitVec 64) (s : State) : Prop where
  rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  leaf : ∀ i < 64, (Translate.el0ReadByte? (seeReset s) (pa + 8 + BitVec.ofNat 64 i)).isSome →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pa + 8 + BitVec.ofNat 64 i)
  walks : FetchBacked57 base (seeReset s)
  host : CertiFFI.Programs.Signer.Function.Card.LessThanBit.HostCfg (seeReset s)
  chip : CertiFFI.Card.Execution.Assumptions.ChipPremises (seeReset s)
  os : IsaWitness.Std.Release.OsMaintainedPremises (seeReset s)
  run : CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun (seeReset s)
  cfgScope : IsaWitness.Std.Cycle.Proof.CfgScope (seeReset s)
  emu : ModelEmulatorOff (seeReset s)
  user : CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP (seeReset s)
  cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
    Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56
  btypeNext : Register.BTypeNext.get (seeReset s).regs = 0#2
  feat : featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true

/-- Residency at `s'`: the argument object is EL0-readable and the 228 code bytes EL0-fetchable
(lessThanBit's `ResidentX`, over isCanonical's footprint). -/
def ResidentI (base pa : BitVec 64) (s' : State) : Prop :=
  (∀ j, j < 72 → (Translate.el0ReadByte? s' (pa + BitVec.ofNat 64 j)).isSome) ∧
    ∀ j, j < 228 → (Translate.el0FetchPA? s' (base + BitVec.ofNat 64 j)).isSome

/-- isCanonical's entry data for `TrustVG`: the argument, its object, the return address, the
entry SP. -/
structure IscE (A : Type) where
  a : A
  pa : OSWitness.Machine.VA
  ret : OSWitness.Machine.VA
  sp0 : OSWitness.Machine.VA

/-- `TrustVG`'s `Entry` at isCanonical: `EntryU` with the entry SP recorded. -/
def iscEntry (limbs : A → List (BitVec 64)) (base : BitVec 64) (e : IscE A) (u : UserSide) :
    Prop :=
  EntryU limbs e.a base e.pa e.ret u ∧ (CertiFFI.Card.OS.Standard.abiView u).sp = e.sp0

/-- `TrustVG`'s `Sys` at isCanonical. -/
def iscSys (base : BitVec 64) (e : IscE A) (s : State) : Prop :=
  EntryS base e.pa s ∧ ResidentI base e.pa s

/-- What the card guarantees at a state `(k, s)` that has returned (or left EL0): the low byte of
`X0` is `res a`, and the frame from the entry `(kE, u0)` holds: `F` unchanged outside the stack
scratch (`CardFrame` with `W := ⊥`). Also the `Stop` predicate of the window. -/
def Done (res : A → BitVec 8) (O : OSContract) (F : OSWitness.Machine.VA → Prop) (depth : Nat) (a : A) (ret : OSWitness.Machine.VA)
    (kE : O.K) (u0 : UserSide) (k : O.K) (s : State) : Prop :=
  (s.regs._PC = ret ∧ (s.regs.gpr[0]).setWidth 8 = res a ∧
    CertiFFI.Card.CardFrame O.space F (fun _ => False) depth kE u0 k (userSide s)) ∨
  s.regs.PSTATE.EL ≠ 0#2

open OSWitness.Linux (linuxOS) in
/-- The per-view body: for every post-seal isCanonical entry `i0` (EL0, `EntryU`, `Sealed`, the
argument block in `F`), and every boundary `i` of the window reached before the first block and
the first stop:
* if the state at `i` has returned (`CardReturned ret`), it satisfies `Done`;
* every own EL0 Sail cycle `p → s'` at index `j < i` whose PC is in the function's own code,
  after ANY env chain `k, s ⇝ kp, p` that keeps `F` (`ViewKept`), writes only the stack scratch
  below the entry SP or a block in `Fresh … i0 j` (`CardOwnWrites`). -/
def CardIscV1Body (real : Type) [SailReal real] (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (limbs : A → List (BitVec 64)) (res : A → BitVec 8)
    (F : UserSide → OSWitness.Machine.VA → Prop) (base lb : BitVec 64) (sealOff : Nat) (depth allocRet sz : Nat)
    (x : RealRun) (ys : List State) (ks : List (linuxOS vvar vdso fa).K) : Prop :=
  ∀ (i0 : Nat) (s0 : State) (kE : (linuxOS vvar vdso fa).K) (a : A) (pa ret : BitVec 64),
    prevState x main ys i0 = some s0 → ks[i0]? = some kE → s0.regs.PSTATE.EL = 0#2 →
    EntryU limbs a base pa ret (userSide s0) → Sealed lb sealOff (userSide s0) →
    (∀ va, ArgBlock pa va → F (userSide s0) va) →
  ∀ i, InWindow x main ys i0 ret i → i ≤ ys.length →
    (∀ j, i0 ≤ j → j < i →
      NoBlockAt (linuxOS vvar vdso fa) real D (tidOf main) x main ys ks j) →
    (∀ j, i0 ≤ j → j < i →
      NoStopAt (Done res (linuxOS vvar vdso fa) (F (userSide s0)) depth a ret kE (userSide s0))
        x main ys ks j) →
    (∀ s k, prevState x main ys i = some s → ks[i]? = some k → CardReturned ret s →
      Done res (linuxOS vvar vdso fa) (F (userSide s0)) depth a ret kE (userSide s0) k s) ∧
    (∀ j s s' k k' kp p, i0 ≤ j → j < i → prevState x main ys j = some s →
      ys[j]? = some s' → ks[j]? = some k → ks[j + 1]? = some k' →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s kp p →
      ViewKept (linuxOS vvar vdso fa) (F (userSide s0)) k (userSide s) kp (userSide p) →
      SailCycleV42 real p s' → p.regs.PSTATE.EL = 0#2 → s'.regs.PSTATE.EL = 0#2 →
      (∃ o, o < 228 ∧ p.regs._PC = base + BitVec.ofNat 64 o) →
      CertiFFI.Card.CardOwnWrites (Fresh x main ys base allocRet sz i0 j)
        (CertiFFI.Card.OS.Standard.abiView (userSide s0)).sp depth (userSide p) (userSide s'))

open OSWitness.Linux (linuxOS) in
/-- **The isCanonical headline statement, launch-bound** (D2042 shape, as `CardLtbV1Launched`):
for every admitted run there is a v1 sequential view such that, if the run launches at `entryPC`,
its launch state satisfies `AtLaunch`, and `CardIscV1Body` holds of the same view. -/
def CardIscV1Launched (real : Type) [SailReal real] (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (limbs : A → List (BitVec 64)) (res : A → BitVec 8)
    (F : UserSide → OSWitness.Machine.VA → Prop) (base lb : BitVec 64) (sealOff : Nat) (depth allocRet sz : Nat)
    (entryPC : OSWitness.Machine.VA) (AtLaunch : (linuxOS vvar vdso fa).K → State → Prop) : Prop :=
  ∀ (x : RealRun), D.Executes x →
    ∃ (k0 : (linuxOS vvar vdso fa).K) (ys : List State) (ks : List (linuxOS vvar vdso fa).K),
      CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0
        ys ks ∧
      ∀ s0, prevState x main ys 0 = some s0 →
        (CertiFFI.Card.OS.Standard.Call.callProj (linuxOS vvar vdso fa) (.running k0 s0)).pc = entryPC →
        AtLaunch k0 s0 ∧
          CardIscV1Body real vvar vdso fa D tidOf main limbs res F base lb sealOff depth allocRet sz
            x ys ks

end CertiFFI.Programs.Signer.Function.Card.IsCanonical
