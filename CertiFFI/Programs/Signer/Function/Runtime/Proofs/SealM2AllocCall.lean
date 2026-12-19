/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SealPremiseM2
public import CertiFFI.Programs.Signer.Function.IsCanonicalAllocCall

/-! D2633 domain checks and the allocation consumer at a projected BL. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal
open IsaWitness.Std.UserView.Abi CertiFFI.Card.Rules.Std.Cycle.Call CertiFFI.Card.Runtime
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard OSWitness.Linux
open CertiFFI.Card.OS.Standard.Call OSWitness.Standard.Call
open CertiFFI.Programs.Signer.Function.IsCanonicalAllocCall
open CertiFFI.Card.Rules.Release.Export.CallRule
open IsaWitness.Std (State)
open Sail (SailReal)
set_option autoImplicit false

variable {r : LaunchRecord} {real : Type} [SailReal real] {D : DeploymentConstraints r.os}
  {X : LaunchRecord → LinuxK → State → Prop}
  {project : RealRun → LinuxK → State → List State → List LinuxK → Prop}

/-- The cut itself needs no first action, launch or successful return. -/
theorem reached_zero {x : RealRun} {s : State} {k : LinuxK} {ys : List State} {ks : List LinuxK}
    (exec : D.Executes x) (cut : X r k s) (view : project x k s ys ks)
    (start : prevState x r.main ys 0 = some s) (first : ks[0]? = some k)
    (el : s.regs.PSTATE.EL = 0#2) (matchesRecord : LaunchMatches r k s) :
    ReachedM2 r real D X project (.running k s) :=
  ⟨x, exec, k, s, ys, ks, cut, view, start, first, 0, s, k, start, first, rfl, el, matchesRecord⟩

/-- At positive indices use the post of the preceding own action, paired
with the kernel at the new index. No next step is required at the last post. -/
theorem reached_succ {x : RealRun} {s₀ s : State} {k₀ k : LinuxK} {ys : List State}
    {ks : List LinuxK} {i : Nat} (exec : D.Executes x) (cut : X r k₀ s₀)
    (view : project x k₀ s₀ ys ks) (start : prevState x r.main ys 0 = some s₀)
    (first : ks[0]? = some k₀) (post : ys[i]? = some s) (kernel : ks[i+1]? = some k)
    (el : s.regs.PSTATE.EL = 0#2) (matchesRecord : LaunchMatches r k s) :
    ReachedM2 r real D X project (.running k s) :=
  ⟨x, exec, k₀, s₀, ys, ks, cut, view, start, first, i+1, s, k, post, kernel, rfl, el, matchesRecord⟩

theorem EntriesIsCanonical.reached {st : CallSt LinuxK} {bs : List (IsaWitness.Std.UserView.Abi.VA × Nat)}
    (h : EntriesIsCanonical r real D X project st bs) :
    ReachedM2 r real D X project st := h.1

theorem m2_alloc_call (r : LaunchRecord) (real : Type) [SailReal real]
    (D : OSWitness.Deploy.DeploymentConstraints r.os) (X : LaunchRecord → LinuxK → State → Prop)
    (project : RealRun → LinuxK → State → List State → List LinuxK → Prop)
    (hP : leanHeapPremiseM2 r real D X project) :
    ∃ M : HeapModel, M.Sound (Lof r) (KWof r) ∧
      ∀ (calls : List (IsaWitness.Std.UserView.Abi.VA × Σ σ : Type, CallContractW σ))
        (s : CallSt OSWitness.Linux.LinuxK) (h : Heap),
        ReachedM2 r real D X project s →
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

end CertiFFI.Programs.Signer.Runtime.Seal
end
