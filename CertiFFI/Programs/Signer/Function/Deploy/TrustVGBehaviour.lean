/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGNC
public import CertiFFI.Programs.Signer.Function.Deploy.ContractClaims
/-!
# CertiFFI.Deploy.TrustVGBehaviour (row V: the family's program-side obligations)

The family form of `ProgBehaviour` (draft 4 §5; reviewer-2 ASK-2 / C1a MED (c)): the named
program premises from which `GAdmissible` is DERIVED, never premised. Definitions and the OPEN
derivation claim (proved in `TrustVGNCProofs`).
* `footprintAtEntries`: `FootprintOK (F e)` at every post-seal family entry. Guarded by the
  entry, unlike the card's static `FootprintOK vvar F`: a per-entry footprint such as
  isCanonical's frame `[sp0 - 64, sp0)` is low-half only at real entries, so an unguarded
  `∀ e, FootprintOK vvar (F e)` would be false (vacuous premise).
* b5 `sealedAtEntries` (D-SEALMARK): at every post-seal family entry the record is sealed.
* b-in `inputsAdmissible` (D-SEALRES): at every post-seal family entry, the entry's sets lie in
  regions with the needed permissions and inside `F e`; `F e` avoids the rseq kernel fields, the
  unfaulted stack reserve and the lazy-free pages; the sets are `RangeOK` there; `rseq_cs` reads 0.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Deploy
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy

/-- The family's run-level program obligations (b5, b-in). -/
structure GBehaviour (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (L : Launcher) (lb : BitVec 64) (sealOff : Nat) {E : Type}
    (Entry : E → UserSide → Prop) (Rd Rx Rw F : E → VA → Prop) : Prop where
  sealedAtEntries : ∀ x ys ks i0 s0 k e,
    GEntryAt vvar vdso fa real D tidOf main lb sealOff Entry x ys ks i0 s0 k e →
    SealedK L (tidOf main) k
  footprintAtEntries : ∀ x ys ks i0 s0 k e,
    GEntryAt vvar vdso fa real D tidOf main lb sealOff Entry x ys ks i0 s0 k e →
    FootprintOK vvar (F e)
  inputsAdmissible : ∀ x ys ks i0 s0 k e,
    GEntryAt vvar vdso fa real D tidOf main lb sealOff Entry x ys ks i0 s0 k e →
    (∀ va, Rx e va → OSWitness.Linux.space.execAllowed k va) ∧
    (∀ va, Rd e va ∨ Rx e va ∨ Rw e va →
      (∃ r, k.regions va = some r ∧ r.perms.read = true) ∧ F e va) ∧
    (∀ va, Rw e va → ∃ r, k.regions va = some r ∧ r.perms.write = true) ∧
    (∀ a, k.rseqReg (tidOf main) = some a → ∀ va, F e va →
      ¬ InBuffers (OSWitness.Linux.linuxRseq a.1).kernelFields va) ∧
    (∀ va, F e va → ¬ k.stackReserve va) ∧ (∀ va, F e va → ¬ k.lazyFree va) ∧
    RangeOK (Rd e) (Rx e) (Rw e) s0 ∧
    (∀ a, k.rseqReg (tidOf main) = some a →
      OSWitness.Linux.readLE (OSWitness.Linux.space.content k (userSide s0)) (a.1 + 8#64) 8 =
        some 0)

/-- **OPEN (family form of `admissible_of_behaviour_claim`).** -/
def gAdmissible_of_behaviour_claim : Prop :=
  ∀ (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (L : Launcher) (lb : BitVec 64) (sealOff : Nat) (E : Type)
    (Entry : E → UserSide → Prop) (retOf : E → VA) (Rd Rx Rw F : E → VA → Prop),
    GBehaviour vvar vdso fa real D tidOf main L lb sealOff Entry Rd Rx Rw F →
    GAdmissible vvar vdso fa real D tidOf main L lb sealOff Entry retOf Rd Rx Rw F

end CertiFFI.Programs.Signer.Function.Deploy
