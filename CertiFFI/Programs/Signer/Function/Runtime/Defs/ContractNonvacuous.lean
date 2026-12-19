/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.ContractCard
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardClosedDefs
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerFacts
/-!
# CertiFFI.Programs.Signer.Runtime.ContractNonvacuous

Contract phase W4 (claim first; reviewer-2 06:02Z HIGH-1 / MED-1 and burn-3 C1 / C2 applied):
the OPEN statement `contract_nonvacuous_claim prog act` at the signer's cited instance:
`D := signerD r path fp F₀ E` (only the run filter `E`, the record and the deployment's own
parameters are chosen), `L := ⟨[prog]⟩`, `b := r.base`, `P := SignerFacts.lessThanBit`,
`F := SignerFootprint r`, `vvar`/`vdso`/`fa`/`tidOf`/`main` from `r`; the record's seccomp
decision is pinned by `V1FilterSpec`: no filter allows everything, the launcher's filter decides
by `act`. The claim is cited at the measured v1 filter (`prog`, `act` from the D-SECCOMP
evidence; boss decision pending, default (A)).
Conjuncts: every hypothesis of claims 2 and 4 (D2049); `Contract`; and, on ONE execution's view
carrying the contract body: a card entry, the guard HOLDING over an executed window step with an
EL0 state at `i` (MED-1 / C1), and the guard TRIPPING at a real post-seal (`SealedK`) step
`j ≥ i0` (C2).
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine OSWitness.Contract
open OSWitness.Standard OSWitness.Deploy
open OSWitness.Linux (linuxOS)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy

/-- The record's seccomp decision at the v1 launcher: with no filter every call is allowed; with
the launcher's filter `prog` the decision is `act`. -/
def V1FilterSpec (prog : List Nat) (act : Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) : Prop :=
  (∀ nr args, fa [] nr args = .allow) ∧ ∀ nr args, fa [prog] nr args = act nr args

/-- The contract body on one view `(x, k0, ys, ks)` (what `Contract` asserts for `x`). -/
def ContractBodyAt (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (L : Launcher) (Pin : RealRun → OSWitness.Linux.LinuxK → List State → Prop) (x : RealRun)
    (k0 : OSWitness.Linux.LinuxK) (ys : List State) (ks : List OSWitness.Linux.LinuxK) : Prop :=
  CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data (linuxOS vvar vdso fa) Rat D tidOf main x k0 ys ks ∧
    Pin x k0 ys ∧
  ∀ (W : WinSpec) (i0 : Nat) (s0 : State) (k : OSWitness.Linux.LinuxK),
    prevState x main ys i0 = some s0 → s0.regs.PSTATE.EL = 0#2 → ks[i0]? = some k →
    W.entry (userSide s0) → Admissible vvar L W (tidOf main) k s0 →
    WindowBody vvar vdso fa Rat D tidOf main W x ys ks i0 s0

/-- **OPEN (W4).** At the signer's instance with the v1 launcher `⟨[prog]⟩`: claims 2/4's
hypotheses hold together, the contract holds, and one execution's view carries the contract body,
a card entry, the guard holding over an executed window step, and the guard tripping at a real
post-seal call: `StepSyncP`'s decomposition taken at the real call itself (env endpoint `s`,
trivial chain; its entry from `s` is an SVC (EC `0x15`) for `write(1, _, 64)`), so `PredW` is
evaluated at the real call's own decomposition (burn-3 / reviewer-2 MED-W4-1, fix (a)). This
implies `StepSyncP … k1 s k1' s'`. -/
def contract_nonvacuous_claim (prog : List Nat)
    (act : Nat → (Fin 6 → BitVec 64) → SeccompAction) : Prop :=
  ∃ (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop),
    V1FilterSpec prog act r.fa ∧
    SignerFacts.lessThanBit.Ok ∧ LaunchOK r.base SignerFacts.lessThanBit ∧
    FootprintOK r.vvar (SignerFootprint r) ∧
    ProgBehaviour r.vvar r.vdso r.fa Rat (signerD r path fp F₀ E) r.tidOf r.main ⟨[prog]⟩ r.base
      SignerFacts.lessThanBit (SignerFootprint r) ∧
    Contract r.vvar r.vdso r.fa Rat (signerD r path fp F₀ E) r.tidOf r.main ⟨[prog]⟩
      (fun x k0 ys => LaunchPin r.vvar r.vdso r.fa r.main
        (r.base + BitVec.ofNat 64 SignerFacts.lessThanBit.entryOff)
        (ImageAtLaunchP r.vvar r.vdso r.fa r.base SignerFacts.lessThanBit) x k0 ys []) ∧
    ∃ (x : RealRun) (k0 : OSWitness.Linux.LinuxK) (ys : List State)
      (ks : List OSWitness.Linux.LinuxK),
      (signerD r path fp F₀ E).Executes x ∧
      ContractBodyAt r.vvar r.vdso r.fa (signerD r path fp F₀ E) r.tidOf r.main ⟨[prog]⟩
        (fun x k0 ys => LaunchPin r.vvar r.vdso r.fa r.main
          (r.base + BitVec.ofNat 64 SignerFacts.lessThanBit.entryOff)
          (ImageAtLaunchP r.vvar r.vdso r.fa r.base SignerFacts.lessThanBit) x k0 ys [])
        x k0 ys ks ∧
      ∃ (i0 : Nat) (s0 : State) (k : OSWitness.Linux.LinuxK),
        CardEntryAt r.vvar r.vdso r.fa Rat (signerD r path fp F₀ E) r.tidOf r.main r.base
          SignerFacts.lessThanBit (SignerFootprint r) x ys ks i0 s0 k ∧
        (∃ i s, i0 < i ∧
          InWindow x r.main ys i0
            ((cardWin r.base SignerFacts.lessThanBit (SignerFootprint r)).ret (userSide s0)) i ∧
          prevState x r.main ys i = some s ∧ s.regs.PSTATE.EL = 0#2 ∧
          NoCallSince (linuxOS r.vvar r.vdso r.fa) Rat (signerD r path fp F₀ E) (r.tidOf r.main)
            (PredW (linuxOS r.vvar r.vdso r.fa)
              (cardWin r.base SignerFacts.lessThanBit (SignerFootprint r)) (userSide s0))
            x r.main ys ks i0 i) ∧
        (∃ j s s' k1 k1' kp t, i0 ≤ j ∧ prevState x r.main ys j = some s ∧ ys[j]? = some s' ∧
          ks[j]? = some k1 ∧ ks[j + 1]? = some k1' ∧ SealedK ⟨[prog]⟩ (r.tidOf r.main) k1 ∧
          -- `StepSyncP` at the REAL call's own decomposition: env endpoint `p = s` (trivial
          -- chain), entry from `s` itself (burn-3 / reviewer-2 MED-W4-1, fix (a))
          EnvChain (linuxOS r.vvar r.vdso r.fa) (signerD r path fp F₀ E) (r.tidOf r.main) k1 s
            kp s ∧
          PredW (linuxOS r.vvar r.vdso r.fa)
            (cardWin r.base SignerFacts.lessThanBit (SignerFootprint r)) (userSide s0) k1 s kp s ∧
          EntryStep Rat s t ∧ (entryOf s t).kind = .sync ∧ (entryOf s t).ec = 0x15#6 ∧
          callNr (userSide s) = 64 ∧ callArgs (userSide s) 0 = 1#64 ∧
          callArgs (userSide s) 2 = 64#64 ∧
          ((linuxOS r.vvar r.vdso r.fa).Event s t kp (r.tidOf r.main)
              (.resume s' (r.tidOf r.main) k1') ∨
            ((linuxOS r.vvar r.vdso r.fa).Event s t kp (r.tidOf r.main) (.block k1') ∧ s' = t)))

end CertiFFI.Programs.Signer.Runtime
