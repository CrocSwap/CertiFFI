/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Runtime.Defs.PremiseM2
public import CertiFFI.Programs.Signer.Function.IsCanonicalAllocCall
public import OSWitness.Standard.V1CallStepFacts
/-!
# The closed premise drives `callRule` at the real call site, over OSWitness (lane CC piece 5)

`m2_alloc_call`: from `leanHeapPremiseM2` (the closed proposition the premises.tsv row names), for
every launch record and deployment, `isCanonical_alloc_call` holds at the CONCRETE step
`OSWitness.Standard.Call.CallStep` with the content projection and the narrowed, absorbing
`Terminal`: the premise, the generic call rule and the call site compose with no further glue.
`m2_terminal_absorbing`: the `Terminal` it is stated with is absorbing (`SatisfiesSafeW`'s
requirement).
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle.Call CertiFFI.Generic.Runtime
open OSWitness.Standard.Call CertiFFI.Programs.Signer.Function.IsCanonicalAllocCall
open IsaWitness.Release.Export.CallRule
open Sail (SailReal)
set_option autoImplicit false

theorem m2_alloc_call (hP : leanHeapPremiseM2) (r : LaunchRecord) (real : Type) [SailReal real]
    (D : OSWitness.Deploy.DeploymentConstraints r.os) :
    ∃ M : HeapModel, M.Sound (Lof r) (KWof r) ∧
      ∀ (calls : List (IsaWitness.Std.UserView.Abi.VA × Σ σ : Type, CallContractW σ))
        (s : CallSt OSWitness.Linux.LinuxK) (h : Heap),
        (r.base + 0x310cc8#64, ⟨Heap, AllocSmall M 40 8192⟩) ∈ calls →
        (callProj r.os s).pc = r.base + 0x1b8e9c#64 →
        readLE (callProj r.os s).toView (callProj r.os s).pc 4 = some allocBlWord →
        BlEntryW (CallStep r.os real D (r.tidOf r.main)) (callProj r.os) (Resvof r)
          (r.base + 0x310cc8#64) (AllocSmall M 40 8192) h s →
        (∃ u, CallStep r.os real D (r.tidOf r.main) s u ∧
          (callProj r.os u).pc = r.base + 0x310cc8#64) →
        (∃ t, StepWithCallsW (CallStep r.os real D (r.tidOf r.main)) (callProj r.os) Terminal
          calls s t ∧ CallEndW (callProj r.os) Terminal s t) ∧
        ∀ t, StepWithCallsW (CallStep r.os real D (r.tidOf r.main)) (callProj r.os) Terminal
            calls s t →
          (CallStep r.os real D (r.tidOf r.main) s t ∧ ¬ BlStepW (callProj r.os) calls s t) ∨
          Terminal t ∨ ((callProj r.os t).pc = r.base + 0x1b8ea0#64 ∧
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
  isCanonical_alloc_call (hP r real D)

theorem m2_terminal_absorbing (r : LaunchRecord) (real : Type) [SailReal real]
    (D : OSWitness.Deploy.DeploymentConstraints r.os) (x y : CallSt OSWitness.Linux.LinuxK)
    (hx : Terminal x) : ¬ CallStep r.os real D (r.tidOf r.main) x y :=
  callStep_terminal_absorbing hx

end CertiFFI.Programs.Signer.Runtime
end
