/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustV
/-!
# CertiFFI.Deploy.Contract

The program-independent deployment contract `Contract` (D2087 design note draft 4; Doug D2102 /
D2103: launcher policy inside C, kernel-record gate, non-call weakening in contract scope), as
DEFINITIONS ONLY (phase C1). Nothing here is cited; the claims about it are OPEN stubs in
`ContractClaims`.

* `SysCfgR` / `SysCfgM`: `CardEntryS`'s 11 program-independent fields, split by what they read
  (MED-6): registers only, or memory and tables (`rdd`, `os.memCfg`, `os.dataBacked`).
* `RangeOK Rd Rx Rw`: the range facts for read / fetch / write sets (generalises `leafA/leafB`,
  `walks`, `ResidentX`).
* `WinSpec`: what a program supplies as data, as functions of the entry user side.
* `Launcher`: the launcher policy L (the seccomp filter program); mlockall in force is the kernel
  record's `mlockedAll` (OSW S0, D2103), read by `SealedK.locked`.
* `SealedK`, `Admissible`: the kernel-record gate and the permission-aware guards (HIGH-2/3).
* `StepSyncP` / `NoCallSince` / `PredW`: Doug D2158's guard, form (i'): no view step since the
  window opened has a synchronous decomposition whose env endpoint satisfies the trust side's own
  env predicate (`PredW` here).
* `WindowBody`, `Contract`: one view per execution; every admissible window inside it.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit

section Sys
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate

/-- The register-only system facts of a state (read at the cycle start `seeReset s`). -/
structure SysCfgR (s : State) : Prop where
  host : HostCfg (seeReset s)
  chip : CertiFFI.Card.Execution.Assumptions.ChipPremises (seeReset s)
  software : KernelMaintainedCfg (seeReset s).regs
  debugOff : Debug.Off (seeReset s)
  catchQuiet : Exception.CatchQuiet (seeReset s)
  cycleReady : CycleReady (seeReset s).regs
  syncCfg : UserView.CycleSynchronousEntryConfig (seeReset s).regs
  pmuUserOff : PerfUserAccessOff (seeReset s)
  noStep : (seeReset s).regs.PSTATE.SS = 0#1
  run : CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun (seeReset s)
  cfgScope : IsaWitness.Std.Cycle.Proof.CfgScope (seeReset s)
  emu : ModelEmulatorOff (seeReset s)
  user : CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP (seeReset s)
  cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
    Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56
  btypeNext : Register.BTypeNext.get (seeReset s).regs = 0#2
  feat : featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true
  /-- Doug D2404 (a), as `CardEntryS.featOff`: FEAT_NV2/GCS/PMUv3_ICNTR not implemented. -/
  featOff : featureAt s.regs .FEAT_NV2 = false ∧ featureAt s.regs .FEAT_GCS = false ∧
    featureAt s.regs .FEAT_PMUv3_ICNTR = false
  /-- Doug D2404 (a), as `CardEntryS.tlb`: the model's TLB is disabled. -/
  tlb : Register.__tlb_enabled.get s.regs = false
  /-- Doug D2404 (a), as `CardEntryS.a64`: the last decoded encoding is not T16. -/
  a64 : s.regs.«__ThisInstrEnc» ≠ .__T16

/-- The memory/table-reading system facts (MED-6): call-gated in `WindowBody`. -/
structure SysCfgM (s : State) : Prop where
  rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  memCfg : Mem.Store.MemPremises (seeReset s)
  dataBacked : Cycle.DataMemoryBacked (seeReset s)

end Sys

section Range
open IsaWitness.Std.Translate (el0ReadByte? el0FetchPA?)

/-- `FetchBacked` over a set of fetch VAs (the card's is `base + 4j`, `j < 35`). -/
def FetchBackedOn (Rx : VA → Prop) (u : State) : Prop :=
  ∀ va, Rx va → ∀ c, Translate.cfgAt u va = some c →
    ∀ a ∈ (Translate.translate c (Translate.memOf u) fetchAccess va).reads, ∀ i, i < 8 →
      (u.mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false

/-- The range facts for a read set `Rd`, a fetch set `Rx` and a write set `Rw` (sve-byte GAP 2):
readable bytes have normal leaves, the fetch walks are backed, every byte is EL0-readable, the
fetch set is EL0-fetchable, the write set EL0-writable. -/
structure RangeOK (Rd Rx Rw : VA → Prop) (s : State) : Prop where
  leaf : ∀ va, Rd va ∨ Rx va ∨ Rw va → (el0ReadByte? (seeReset s) va).isSome →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) va
  walks : FetchBackedOn Rx (seeReset s)
  read : ∀ va, Rd va ∨ Rx va ∨ Rw va → (el0ReadByte? s va).isSome
  fetch : ∀ va, Rx va → (el0FetchPA? s va).isSome
  write : ∀ va, Rw va → (IsaWitness.Std.Leak.el0WritePA? s va).isSome

end Range

/-- A window specification: what a program supplies, as data. Every field is a function of the
entry user side `u0` (the card: objects `x0`/`x1`, return `x30`; isCanonical: also `sp`). -/
structure WinSpec where
  entry : UserSide → Prop
  ret : UserSide → VA
  Rd : UserSide → VA → Prop
  Rx : UserSide → VA → Prop
  Rw : UserSide → VA → Prop
  F : UserSide → VA → Prop

/-- The launcher policy L (Doug D2102 D3: one contract per launcher): its seccomp filter program.
A cited `Contract` fixes it concretely (`filters := [v1Filter]`, reviewer-2 (a)). -/
structure Launcher where
  filters : List (List Nat)

/-- The kernel record after the seal (D2103 D1): the launcher's filter exactly, no-new-privs, not
dumpable, one thread, every handled signal blocked and fatal by default, mlockall in force. -/
structure SealedK (L : Launcher) (tid : Nat) (k : OSWitness.Linux.LinuxK) : Prop where
  filter : k.seccompFilters = L.filters
  nnp : k.noNewPrivs = true
  dump : k.dumpable = false
  single : k.threads = [tid]
  handlers : OSWitness.Standard.HandledBlocked k tid
  locked : k.mlockedAll = true

/-- The admissibility of window `W` entered at state `s` with kernel record `k` (draft 4 §2;
HIGH-2 `noVvar`/`noStack`, HIGH-3 permission-aware `readOK`/`writeOK`; Doug D2133: the entry facts
`residentAtEntry` (EXACTLY the window's `RangeOK` at `s`) and `rseqCsClear` are checked here, on
the program side, so `Contract` claims only their PERSISTENCE across non-call steps). -/
structure Admissible (vvar : VA) (L : Launcher) (W : WinSpec) (tid : Nat)
    (k : OSWitness.Linux.LinuxK) (s : State) : Prop where
  sealed : SealedK L tid k
  exec : ∀ va, W.Rx (userSide s) va → OSWitness.Linux.space.execAllowed k va
  readOK : ∀ va, W.Rd (userSide s) va ∨ W.Rx (userSide s) va ∨ W.Rw (userSide s) va →
    ∃ r, k.regions va = some r ∧ r.perms.read = true
  writeOK : ∀ va, W.Rw (userSide s) va → ∃ r, k.regions va = some r ∧ r.perms.write = true
  inF : ∀ va, W.Rd (userSide s) va ∨ W.Rx (userSide s) va ∨ W.Rw (userSide s) va →
    W.F (userSide s) va
  low : ∀ va, W.F (userSide s) va → va.getLsbD 55 = false
  noVvar : ∀ va, W.F (userSide s) va → ¬ InBuffers [⟨vvar, OSWitness.Linux.vvarLen⟩] va
  noRseq : ∀ a, k.rseqReg tid = some a → ∀ va, W.F (userSide s) va →
    ¬ InBuffers (OSWitness.Linux.linuxRseq a.1).kernelFields va
  noStack : ∀ va, W.F (userSide s) va → ¬ k.stackReserve va
  noLazy : ∀ va, W.F (userSide s) va → ¬ k.lazyFree va
  residentAtEntry : RangeOK (W.Rd (userSide s)) (W.Rx (userSide s)) (W.Rw (userSide s)) s
  rseqCsClear : ∀ a, k.rseqReg tid = some a →
    OSWitness.Linux.readLE (OSWitness.Linux.space.content k (userSide s)) (a.1 + 8#64) 8 = some 0

/-- A `Pred`-GOOD SYNCHRONOUS decomposition of the step `(k, s) → (k', s')` (Doug D2158, guard
(i')): an env chain to `(kp, p)` whose endpoint satisfies `Pred` (the trust side's own, un-gated
env predicate), then a synchronous entry (a call or a fault) whose event resumes or blocks. -/
def StepSyncP (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tid : O.Tid) (Pred : O.K → State → O.K → State → Prop) (k : O.K) (s : State) (k' : O.K)
    (s' : State) : Prop :=
  ∃ kp p t, EnvChain O D tid k s kp p ∧ Pred k s kp p ∧ EntryStep real p t ∧
    (entryOf p t).kind = .sync ∧
    (O.Event p t kp tid (.resume s' tid k') ∨ (O.Event p t kp tid (.block k') ∧ s' = t))

/-- **The non-call guard (Doug D2158, form (i')).** No view step in `[i0, i)` has a `Pred`-good
synchronous decomposition: every decomposition of each step whose env endpoint satisfies `Pred`
is non-synchronous. No determinism lemma is needed: quantifying over every `Pred`-good
decomposition only strengthens the guard (the contract claims less); the D-CONTRACT row argues
from deployment that the real decomposition is `Pred`-good. -/
def NoCallSince (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tid : O.Tid) (Pred : O.K → State → O.K → State → Prop) (x : RealRun) (main : Nat)
    (ys : List State) (ks : List O.K) (i0 i : Nat) : Prop :=
  ∀ j s s' k k', i0 ≤ j → j < i → prevState x main ys j = some s → ys[j]? = some s' →
    ks[j]? = some k → ks[j + 1]? = some k' → ¬ StepSyncP O real D tid Pred k s k' s'

/-- `WindowBody`'s un-gated env predicate (D2158: the guard's `Pred` on the contract side). -/
def PredW (O : OSContract) (W : WinSpec) (u0 : UserSide) (k : O.K) (s : State) (kp : O.K)
    (p : State) : Prop :=
  p.regs.PSTATE.EL = 0#2 → SysCfgR p ∧ SysCfgM p ∧ RangeOK (W.Rd u0) (W.Rx u0) (W.Rw u0) p ∧
    ViewKept O (W.F u0) k (userSide s) kp (userSide p)

/-- The window body of `W` entered at view index `i0` (state `s0`): `TrustVBody`'s three clauses,
with `CardEntryS ∧ ResidentX` replaced by `SysCfgR` (unconditional) and `SysCfgM ∧ RangeOK`
(gated by `NoCallSince (PredW …)` up to the current state, i.e. `[i0, i)`: clause (3)'s
predicate is about the pre-action state `p` of step `i`), and `F := W.F u0`. -/
def WindowBody (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (W : WinSpec) (x : RealRun) (ys : List State)
    (ks : List OSWitness.Linux.LinuxK) (i0 : Nat) (s0 : State) : Prop :=
  let O := OSWitness.Linux.linuxOS vvar vdso fa
  let u0 := userSide s0
  (∀ k, ks[i0]? = some k → LinuxQuiet (tidOf main) (W.F u0) k u0 ∧
    RseqCsIsolated (tidOf main) k) ∧
  (∀ i s, InWindow x main ys i0 (W.ret u0) i → prevState x main ys i = some s →
    s.regs.PSTATE.EL = 0#2 → SysCfgR s ∧
      (NoCallSince O real D (tidOf main) (PredW O W u0) x main ys ks i0 i →
        SysCfgM s ∧ RangeOK (W.Rd u0) (W.Rx u0) (W.Rw u0) s)) ∧
  (∀ i s s' k k', i0 ≤ i → InWindow x main ys i0 (W.ret u0) (i + 1) →
    prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k → ks[i + 1]? = some k' →
    OwnStepW O
      (fun k s kp p => p.regs.PSTATE.EL = 0#2 → SysCfgR p ∧
        (NoCallSince O real D (tidOf main) (PredW O W u0) x main ys ks i0 i →
          SysCfgM p ∧ RangeOK (W.Rd u0) (W.Rx u0) (W.Rw u0) p) ∧
        ViewKept O (W.F u0) k (userSide s) kp (userSide p))
      real D (tidOf main) k s k' s')

/-- **The deployment contract** (D2087 draft 4, D2102/D2103; narrowed to persistence, D2133):
every execution has ONE v1 sequential view on which the launch pin `Pin` holds and every
admissible window has its body.
`Pin` is the image binding at launch, PER PROGRAM (reviewer-2 (b), interim until OSW names the
launched executable; the intended program-independent form `∀ P, LaunchedAs P x →
ImageAtLaunchP …` is OPEN): the claims instantiate it at the program's `LaunchPin`. -/
def Contract (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (L : Launcher)
    (Pin : RealRun → OSWitness.Linux.LinuxK → List State → Prop) : Prop :=
  ∀ x, D.Executes x → ∃ (k0 : OSWitness.Linux.LinuxK) (ys : List State)
      (ks : List OSWitness.Linux.LinuxK),
    Card.LessThanBit.SeqViewV1Data (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x k0 ys
      ks ∧
    Pin x k0 ys ∧
    ∀ (W : WinSpec) (i0 : Nat) (s0 : State) (k : OSWitness.Linux.LinuxK),
      prevState x main ys i0 = some s0 → s0.regs.PSTATE.EL = 0#2 → ks[i0]? = some k →
      W.entry (userSide s0) → Admissible vvar L W (tidOf main) k s0 →
      WindowBody vvar vdso fa real D tidOf main W x ys ks i0 s0

end CertiFFI.Programs.Signer.Function.Deploy
