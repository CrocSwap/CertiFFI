/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Deploy.Contract
public import CertiFFI.Generic.Abi.Defs.ProgramFacts
public import CertiFFI.Generic.Card.CardFrame
/-!
# CertiFFI.Generic.Deploy.ContractClaims

Phase C1 (claim first, boss / reviewer-2): the generic contract claims as OPEN statements (`def …
: Prop`), each later replaced by a theorem of the SAME type. The card-level claims (the non-call
card, the signer composition, `contract_nonvacuous`) follow in C1b.

* `TrustVBodyNC` / `TrustVLNC`: Doug D2 (contract scope only): `TrustVBody`'s clauses (2) and (3)
  guarded by "no synchronous entry since the window opened" (`NoCallSince`). The cited `TrustV` /
  `TrustVL` are unchanged; `trustVLNC_of_trustVL_claim` is the sanity link (weaker hypothesis).
* `trustVLNC_of_contract_claim`: `Contract` ∧ program facts → `TrustVLNC` (claim 2).
* `rangeOK_of_regionExact_claim` (reviewer-2 ASK-1): the reduction that earns C's generality: on a
  state whose region map is permission-exact, EVERY admissible window's ranges are `RangeOK`.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Generic.Deploy
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open CertiFFI.Generic.Card.LessThanBit

/-- `TrustVBody` with clauses (2) and (3) guarded by `NoCallSince` (Doug D2, contract scope). -/
def TrustVBodyNC (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : VA → Prop) (base lb : BitVec 64)
    (img : IsaWitness.Std.UserView.Abi.Image) (sealOff : Nat)
    (x : RealRun) (ys : List State) (ks : List OSWitness.Linux.LinuxK) : Prop :=
  let O := OSWitness.Linux.linuxOS vvar vdso fa
  ∀ (i0 : Nat) (s0 : State) (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : BitVec 64),
    prevState x main ys i0 = some s0 → s0.regs.PSTATE.EL = 0#2 →
    CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s0) →
    Sealed lb sealOff (userSide s0) →
    (∀ k, ks[i0]? = some k → LinuxQuiet (tidOf main) F k (userSide s0) ∧
      RseqCsIsolated (tidOf main) k) ∧
    (∀ i s, InWindow x main ys i0 ret i → prevState x main ys i = some s →
      s.regs.PSTATE.EL = 0#2 → NoCallSince O real D (tidOf main) x main ys ks i0 i →
      CardEntryS base pa pb s ∧ ResidentX base pa pb s) ∧
    (∀ i s s' k k', i0 ≤ i → InWindow x main ys i0 ret (i + 1) →
      prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
      ks[i + 1]? = some k' → NoCallSince O real D (tidOf main) x main ys ks i0 (i + 1) →
      OwnStepW O
        (fun k s kp p => p.regs.PSTATE.EL = 0#2 →
          CardEntryS base pa pb p ∧ ResidentX base pa pb p ∧
            ViewKept O F k (userSide s) kp (userSide p))
        real D (tidOf main) k s k' s')

/-- `TrustVL` with the non-call body. -/
def TrustVLNC (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : VA → Prop) (base lb : BitVec 64)
    (img : IsaWitness.Std.UserView.Abi.Image) (sealOff : Nat) (entryPC : VA)
    (AtLaunch : OSWitness.Linux.LinuxK → State → Prop) : Prop :=
  ∀ x, D.Executes x → ∃ (k0 : OSWitness.Linux.LinuxK) (ys : List State)
      (ks : List OSWitness.Linux.LinuxK),
    Card.LessThanBit.SeqViewV1Data (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x k0
      ys ks ∧
    LaunchPin vvar vdso fa main entryPC AtLaunch x k0 ys ks ∧
    TrustVBodyNC vvar vdso fa real D tidOf main F base lb img sealOff x ys ks

/-- **OPEN (claim 1).** The cited `TrustVL` implies `TrustVLNC` (its body is weaker). -/
def trustVLNC_of_trustVL_claim : Prop :=
  ∀ (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : VA → Prop) (base lb : BitVec 64)
    (img : IsaWitness.Std.UserView.Abi.Image) (sealOff : Nat) (entryPC : VA)
    (AtLaunch : OSWitness.Linux.LinuxK → State → Prop),
    TrustVL vvar vdso fa real D tidOf main F base lb img sealOff entryPC AtLaunch →
      TrustVLNC vvar vdso fa real D tidOf main F base lb img sealOff entryPC AtLaunch

/-! ## Program facts at a load base -/

/-- The card image of the program facts, in the card vocabulary's `Image`. -/
def cardImage (P : CertiFFI.Generic.Abi.ProgramFacts) : IsaWitness.Std.UserView.Abi.Image :=
  ⟨P.card.entry, P.card.len, P.card.code⟩

/-- The launch at base `b` is in range (the D2081 tightening): page aligned, image below `2^47`. -/
def LaunchOK (b : VA) (P : CertiFFI.Generic.Abi.ProgramFacts) : Prop :=
  b.toNat % 4096 = 0 ∧ b.toNat + P.span < 2 ^ 47

/-- The launch state holds the program's image at base `b` (every loaded byte, `stored`), and
starts at its entry. -/
def ImageAtLaunchP (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (b : VA)
    (P : CertiFFI.Generic.Abi.ProgramFacts) (k0 : OSWitness.Linux.LinuxK) (s0 : State) : Prop :=
  (∀ va byte, P.stored b va = some byte →
    OSWitness.Standard.Call.callContent (OSWitness.Linux.linuxOS vvar vdso fa) (.running k0 s0) va =
      some byte) ∧
  (OSWitness.Standard.Call.callProj (OSWitness.Linux.linuxOS vvar vdso fa) (.running k0 s0)).pc =
    b + BitVec.ofNat 64 P.entryOff

/-- The card's window at base `b` with footprint `F`: entry = card entry + seal marker; read set
the two limb objects; fetch set the card code; no write set. -/
def cardWin (b : VA) (P : CertiFFI.Generic.Abi.ProgramFacts) (F : VA → Prop) : WinSpec where
  entry u := ∃ a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : BitVec 64,
    CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 (b + BitVec.ofNat 64 P.card.entry) pa pb ret b
      (cardImage P) u ∧ Sealed b P.sealOff u
  ret u := (OSWitness.Standard.abiView u).gpr 30
  Rd u va := ∃ i, i < 32 ∧ (va = (OSWitness.Standard.abiView u).gpr 0 + 8 + BitVec.ofNat 64 i ∨
    va = (OSWitness.Standard.abiView u).gpr 1 + 8 + BitVec.ofNat 64 i)
  Rx _ va := ∃ j, j < P.card.len ∧ va = b + BitVec.ofNat 64 (P.card.entry + j)
  Rw _ _ := False
  F _ := F

/-- The program-behaviour obligations used by claim 2 (draft 4 §5; reviewer-2 ASK-2: a named
P-row premise, supplied at the witness run by construction). `sealedAtEntries` (b5, D-SEALMARK):
at every card entry of every valid view, the kernel record is sealed. It is stated over every
valid view because `SealedK`'s fields (filter, nnp, dumpable, threads, locked) are fixed by the
call rows the run executed, so all valid views agree on them (reviewer-2: check).
`windowAdmissible`: at such an entry the card's window is admissible (inputs readable and outside
the unfaulted stack reserve; b1/b7). -/
structure ProgBehaviour (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (L : Launcher) (b : VA)
    (P : CertiFFI.Generic.Abi.ProgramFacts) (F : VA → Prop) : Prop where
  admissibleAtEntries : ∀ x, D.Executes x → ∀ k0 ys ks,
    Card.LessThanBit.SeqViewV1Data (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x k0
      ys ks →
    ∀ i0 s0 k, prevState x main ys i0 = some s0 → s0.regs.PSTATE.EL = 0#2 → ks[i0]? = some k →
      (cardWin b P F).entry (userSide s0) →
      Admissible vvar L (cardWin b P F) (tidOf main) k (userSide s0)

/-- **OPEN (claim 2).** The contract at `D`, with the program's facts and behaviour, gives the
non-call `TrustVLNC` at the program's card (base `b + card.entry`, seal offset, launched at
`b + entryOff` with the program's image). `F` is the program's footprint (low half, no vvar). -/
def trustVLNC_of_contract_claim : Prop :=
  ∀ (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (L : Launcher) (b : VA)
    (P : CertiFFI.Generic.Abi.ProgramFacts) (F : VA → Prop),
    P.Ok → LaunchOK b P → CertiFFI.Generic.Card.LowHalfFootprint F →
    ProgBehaviour vvar vdso fa real D tidOf main L b P F →
    Contract vvar vdso fa real D tidOf main L
      (fun x k0 ys => LaunchPin vvar vdso fa main (b + BitVec.ofNat 64 P.entryOff)
        (ImageAtLaunchP vvar vdso fa b P) x k0 ys []) →
    TrustVLNC vvar vdso fa real D tidOf main F (b + BitVec.ofNat 64 P.card.entry) b (cardImage P)
      P.sealOff (b + BitVec.ofNat 64 P.entryOff) (ImageAtLaunchP vvar vdso fa b P)

/-! ## The reduction (reviewer-2 ASK-1) -/

section Reduction
open IsaWitness.Std.Translate (el0ReadByte? el0FetchPA?)

/-- The region map of `k` is permission-exact at `s`: every readable region byte is EL0-readable
with a normal leaf, every writable one EL0-writable, every executable one EL0-fetchable with a
backed fetch walk. -/
def RegionExact (k : OSWitness.Linux.LinuxK) (s : State) : Prop :=
  ∀ va r, k.regions va = some r →
    (r.perms.read = true → (el0ReadByte? s va).isSome ∧ (el0ReadByte? (seeReset s) va).isSome ∧
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) va) ∧
    (r.perms.write = true → (IsaWitness.Std.Leak.el0WritePA? s va).isSome) ∧
    (r.perms.exec = true → (el0FetchPA? s va).isSome ∧ FetchBackedOn (· = va) (seeReset s))

/-- **OPEN (reviewer-2 ASK-1).** On a permission-exact state, EVERY admissible window has its
range facts. -/
def rangeOK_of_regionExact_claim : Prop :=
  ∀ (vvar : VA) (L : Launcher) (tid : Nat) (k : OSWitness.Linux.LinuxK) (s : State),
    RegionExact k s → ∀ (W : WinSpec) (u : UserSide), Admissible vvar L W tid k u →
      RangeOK (W.Rd u) (W.Rx u) (W.Rw u) s

end Reduction
end CertiFFI.Generic.Deploy
