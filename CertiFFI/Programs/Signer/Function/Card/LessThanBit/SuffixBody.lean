/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.MemLink.Interface

public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustV
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealAlloc
public import OSWitness.Standard.V1SeqViewIdx

/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.SuffixBody

D2311 phase 1, piece M1 (Doug D2334/D2350; design note §3): the card body ON THE POST-SEAL SUFFIX
that the link chooses, and the link's start instance. Definitions only. No premise, no axiom.

Under D2350 the link's start predicate sees the suffix it chooses (`Start x s0 kS seq ks`), so
every ghost fact below (kernel records, env-chain endpoints) is of the ONE ∃-chosen suffix. None is
quantified on its own (burn-3 MED-1 on S1a; the M1 binding gap).

* `sufPrev main s0 seq i`: the suffix view's state before own step `i`: `s0` (the recorded seal
  cycle start) at `0`, then the post of the `i`-th own step (`threadStates`).
* `SegStart main seq ks i k`: `k` is the suffix view's kernel record at index `i`: `ks[0]` at `0`,
  else the record right after the own step that produced view state `i - 1` (M2's `ViewAt`:
  `ks'[i+1] = ks[j+1]` at `ownIdx j = i`).
* `SegEnds main s0 seq ks i ka a kb b`: the env segment INTO view index `i + 1` runs from
  `(ka, a)` (the segment start) to `(kb, b)` (the next own step's pre-state and record). These are
  exactly the arguments of M3's `seqView_coreW` hypotheses `hP0` (`i = 0`) and `hP` (`i > 0`), so
  C2 discharges them from `TrustBodyRun` directly.
* `InWindowS`: `InWindow` over `sufPrev`.
* `TrustBodyRun` (M1): `TrustVBody`'s three clauses, verbatim in content, over the suffix:
  - B1 at the entry's kernel record;
  - the window's `CardEntryS`/`ResidentX`;
  - B3's `P` at every env segment in the window.
  Every clause has the same guards (EL0 entry, `CardEntryU`, `Sealed`).
* `PrefixView`: `SeqViewV1Data` without its final output clause, on a PREFIX of `x`'s user states,
  ending at the recorded seal cycle's start state `s0` (the junction).
* `StartSeal SealK` (the D2350 instance; D-TRUSTVPRE's content; `SealK` is S2's statement, a
  parameter here):
  - `SealK kS`;
  - `SealAlloc AL (userSide s0)` (Doug D2367: allocator page ownership measured at the seal, on the
    recorded seal-cycle start; boss 18:23Z placement);
  - a launch prefix view whose last record is `kS`;
  - the exact split `ys.length + (threadStates seq main).length = (x.states main).length`;
  - the pre-seal guard on that split (irqwitness MED-G): no prefix state before the boundary is
    `Sealed` (user side only, so a fact of the real run; static basis L7). It replaces a
    `SealedAfterSeal` stated against `sealPos`, which counts recorded cycles, not states;
  - `TrustBodyRun` on the suffix.
-/

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.OS.MemLink
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard
open OSWitness.Deploy

/-- The suffix view's state before own step `i`. -/
def sufPrev (main : Nat) (s0 : State) (seq : List RunStep) : Nat → Option State
  | 0 => some s0
  | i + 1 => (threadStates seq main)[i]?

/-- `k` is the suffix view's kernel record at view index `i`. -/
def SegStart {K : Type} (main : Nat) (seq : List RunStep) (ks : List K) (i : Nat) (k : K) : Prop :=
  (i = 0 ∧ ks[0]? = some k) ∨
  (∃ pr stp, seq[pr]? = some stp ∧ stp.n = main ∧ stp.env = false ∧
    OSWitness.Standard.ownIdx main seq pr + 1 = i ∧ ks[pr + 1]? = some k)

/-- The env segment into suffix view index `i + 1`: from `(ka, a)` to `(kb, b)`, M3's
`hP0`/`hP` arguments. -/
def SegEnds {K : Type} (main : Nat) (s0 : State) (seq : List RunStep) (ks : List K) (i : Nat)
    (ka : K) (a : State) (kb : K) (b : State) : Prop :=
  (i = 0 ∧ ks[0]? = some ka ∧ a = s0 ∧
    ∃ j st, OSWitness.Standard.EnvSeg seq 0 j ∧ seq[j]? = some st ∧ st.env = false ∧
      ks[j]? = some kb ∧ b = st.pre) ∨
  (∃ pr j stp st, OSWitness.Standard.EnvSeg seq (pr + 1) j ∧ seq[pr]? = some stp ∧
    stp.env = false ∧ seq[j]? = some st ∧ st.env = false ∧
    OSWitness.Standard.ownIdx main seq j = i ∧ ks[pr + 1]? = some ka ∧ a = stp.post ∧
    ks[j]? = some kb ∧ b = st.pre)

/-- Suffix index `i` is in the card window opened at `i0`: no return at any suffix view state in
`[i0, i)`. -/
def InWindowS (main : Nat) (s0 : State) (seq : List RunStep) (i0 : Nat) (ret : BitVec 64)
    (i : Nat) : Prop :=
  i0 ≤ i ∧ ∀ j sj, i0 ≤ j → j < i → sufPrev main s0 seq j = some sj → ¬ CardReturned ret sj

/-- **M1, `TrustBodyRun`**: `TrustVBody`'s clauses on the post-seal suffix `seq`/`ks` from `s0`
that the link chooses. -/
def TrustBodyRun (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (tidOf : Nat → Nat) (main : Nat) (F : OSWitness.Machine.VA → Prop) (base lb : BitVec 64)
    (img : Image) (sealOff : Nat)
    (s0 : State) (seq : List RunStep) (ks : List OSWitness.Linux.LinuxK) : Prop :=
  ∀ (i0 : Nat) (e0 : State) (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : BitVec 64),
    sufPrev main s0 seq i0 = some e0 → e0.regs.PSTATE.EL = 0#2 →
    CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide e0) →
    Sealed lb sealOff (userSide e0) →
    (∀ k, SegStart main seq ks i0 k → LinuxQuiet (tidOf main) F k (userSide e0) ∧
      RseqCsIsolated (tidOf main) k) ∧
    (∀ i s, InWindowS main s0 seq i0 ret i → sufPrev main s0 seq i = some s →
      s.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb s ∧ ResidentX base pa pb s) ∧
    (∀ i ka a kb b, i0 ≤ i → InWindowS main s0 seq i0 ret (i + 1) →
      SegEnds main s0 seq ks i ka a kb b → b.regs.PSTATE.EL = 0#2 →
      CardEntryS base pa pb b ∧ ResidentX base pa pb b ∧
      ViewKept (OSWitness.Linux.linuxOS vvar vdso fa) F ka (userSide a) kb (userSide b))

/-- A launch prefix view of `x` ending at `s0`: `SeqViewV1Data`'s launch, agreement and own-step
clauses on a prefix of `x`'s user states, with the last view state `s0` (the junction with the
suffix). The output clause belongs to the suffix. -/
def PrefixView (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tidOf : Nat → O.Tid) (main : Nat) (x : RealRun) (s0 : State) (k0 : O.K) (ys : List State)
    (ks : List O.K) : Prop :=
  LaunchK O tidOf main x k0 ∧
    ys.map userSide = ((x.states main).map userSide).take ys.length ∧
    ks.length = ys.length + 1 ∧ ks[0]? = some k0 ∧
    (∀ i s s' k k', prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
      ks[i + 1]? = some k' → OwnStep O real D (tidOf main) k s k' s') ∧
    prevState x main ys ys.length = some s0

/-- **The link's start instance (Doug D2350)**: the seal record `kS` satisfies `SealK`; a launch
prefix view ends at `kS` and `s0`; prefix and suffix split `x`'s user states exactly; and the card
body holds on the suffix. -/
def StartSeal (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : OSWitness.Machine.VA → Prop) (base lb : BitVec 64)
    (img : Image) (sealOff : Nat) (SealK : OSWitness.Linux.LinuxK → Prop) (AL : AllocLayout)
    (x : RealRun) (s0 : State) (kS : OSWitness.Linux.LinuxK) (seq : List RunStep)
    (ks : List OSWitness.Linux.LinuxK) : Prop :=
  SealK kS ∧ SealAlloc AL (userSide s0) ∧
    (∃ (k0 : OSWitness.Linux.LinuxK) (ys : List State) (ksp : List OSWitness.Linux.LinuxK),
      PrefixView (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x s0 k0 ys ksp ∧
      ksp.getLast? = some kS ∧
      ys.length + (threadStates seq main).length = (x.states main).length ∧
      (∀ i s, i < ys.length → prevState x main ys i = some s → ¬ Sealed lb sealOff (userSide s))) ∧
    TrustBodyRun vvar vdso fa tidOf main F base lb img sealOff s0 seq ks

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
