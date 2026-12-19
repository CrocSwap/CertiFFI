/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2
public import CertiFFI.Programs.Signer.Function.IsCanonicalAllocCall
public import CertiFFI.Card.OS.Standard.V1CallStepFacts
/-!
# The closed premise drives `callRule` at the real call site, over OSWitness (lane CC piece 5)

`m2_alloc_call`: from `leanHeapPremiseM2 r real D` (the premise the premises.tsv row names, cited
at the real launch record and deployment), `isCanonical_alloc_call` holds at the CONCRETE step
`OSWitness.Standard.Call.CallStep` with the content projection and the narrowed, absorbing
`Terminal`: the caller supplies reachability at the BL source.
`m2_terminal_absorbing`: the `Terminal` it is stated with is absorbing (`SatisfiesSafeW`'s
requirement).
`launch_not_entry` (burn-3 plant route): the launch state of an image-pinned run is never an
isCanonical entry (it starts at `e_entry` = base + `Facts.entryOff`, not base + `isCanonicalOff`), so an "entry"
cannot be a launch state with a chosen `x0`.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime
open IsaWitness.Std.UserView.Abi CertiFFI.Card.Rules.Std.Cycle.Call CertiFFI.Card.Runtime
open CertiFFI.Card.OS.Standard.Call
open OSWitness.Standard.Call CertiFFI.Programs.Signer.Function.IsCanonicalAllocCall
open CertiFFI.Card.Rules.Release.Export.CallRule
open Sail (SailReal)
set_option autoImplicit false

/-- reviewer-2 (tie): `allocBlWord` is the premise's OWN code word at the call site, decided. The call
site lies 4-aligned inside isCanonical, and the word of `isCanonicalCode` (the code the premise's entry
integrity fixes at `r.base + isCanonicalOff`) at that index is `allocBlWord`. So the
`readLE … = some allocBlWord` hypothesis of `m2_alloc_call` is what the premise's code provides there. -/
theorem allocBlWord_in_code :
    Facts.isCanonicalOff ≤ Facts.decref.isCanon64 ∧
    (Facts.decref.isCanon64 - Facts.isCanonicalOff) % 4 = 0 ∧
    isCanonicalCode[(Facts.decref.isCanon64 - Facts.isCanonicalOff) / 4]? = some allocBlWord := by
  decide +kernel

theorem m2_alloc_call (r : LaunchRecord) (real : Type) [SailReal real]
    (D : OSWitness.Deploy.DeploymentConstraints r.os) (hP : leanHeapPremiseM2 r real D) :
    ∃ M : HeapModel, M.Sound (Lof r) (KWof r) ∧
      ∀ (calls : List (IsaWitness.Std.UserView.Abi.VA × Σ σ : Type, CallContractW σ))
        (s : CallSt OSWitness.Linux.LinuxK) (h : Heap),
        ReachedM2 r real D s →
        (callProj r.os s).pc = r.base + allocBlOff →
        readLE (callProj r.os s).toView (callProj r.os s).pc 4 = some allocBlWord →
        BlEntryW (CallStep r.os real D (r.tidOf r.main)) (callProj r.os) (Resvof r)
          (r.base + allocTgtOff) (AllocSmall M 40 8192) h s →
        ∀ t, StepWithCallsW (CallStep r.os real D (r.tidOf r.main)) (callProj r.os) Terminal
            calls s t →
          (CallStep r.os real D (r.tidOf r.main) s t ∧ ¬ BlStepW (callProj r.os) calls s t) ∨
          Terminal t ∨ ((callProj r.os t).pc = r.base + allocRetOff ∧
            ∃ u, CallStep r.os real D (r.tidOf r.main) s u ∧ BlStepW (callProj r.os) calls s u ∧
              ReturnFactsW (callProj r.os) (callContent r.os) (KWof r) (AllocSmall M 40 8192) u h
                t ∧
              ∀ h', (AllocSmall M 40 8192).post (callProj r.os u) h (callProj r.os t) h' →
                (∀ b ∈ h.live, BlocksDisjoint ((callProj r.os t).gpr 0, 40) b) ∧
                (∀ va, InBlock ((callProj r.os t).gpr 0, 40) va →
                  (callProj r.os t).writable va = true) ∧
                ∀ va, InBlock ((callProj r.os t).gpr 0, 40) va →
                  ¬ (Lof r).stackResv va ∧ ¬ (Lof r).image va ∧ ¬ (Lof r).envPages va ∧
                    ¬ KWof r va) :=
  isCanonical_alloc_call hP

theorem m2_terminal_absorbing (r : LaunchRecord) (real : Type) [SailReal real]
    (D : OSWitness.Deploy.DeploymentConstraints r.os) (x y : CallSt OSWitness.Linux.LinuxK)
    (hx : Terminal x) : ¬ CallStep r.os real D (r.tidOf r.main) x y :=
  callStep_terminal_absorbing hx

/-- **The launch state is not an entry** (burn-3 D-LEANHEAP plant route): under the image pin the
launch PC is the ELF entry, which is not isCanonical's. -/
theorem launch_not_entry (r : LaunchRecord) (k0 : OSWitness.Linux.LinuxK)
    (s0 : IsaWitness.Std.State) (h : ImageAtLaunch r k0 s0) :
    (callProj r.os (.running k0 s0)).pc ≠ r.base + isCanonicalOff := by
  intro he
  rw [h.2.2] at he
  have h2 : BitVec.ofNat 64 SignerImage.entryOff = isCanonicalOff := by
    have := congrArg (fun v => v - r.base) he
    simpa [BitVec.add_comm r.base] using this
  revert h2
  decide

/-- Every card entry supplies the same launch provenance used at BL sources. -/
theorem EntriesIsCanonical.reached {r : LaunchRecord} {real : Type} [SailReal real]
    {D : OSWitness.Deploy.DeploymentConstraints r.os} {st : CallSt OSWitness.Linux.LinuxK}
    {bs : List (VA × Nat)} (h : EntriesIsCanonical r real D st bs) : ReachedM2 r real D st := by
  obtain ⟨x, hx, k0, ys, ks, seq, pin, i, s, k, prev, hk, eq, el, _, _, hm, _⟩ := h
  exact ⟨x, hx, k0, ys, ks, seq, pin, i, s, k, prev, hk, eq, el, hm⟩

theorem legacy_implies_called {r : LaunchRecord} {real : Type} [SailReal real]
    {D : OSWitness.Deploy.DeploymentConstraints r.os} (h : leanHeapPremiseM2_legacy r real D) :
    leanHeapPremiseM2 r real D :=
  LeanHeapPremise.toCalled h

end CertiFFI.Programs.Signer.Runtime
end
