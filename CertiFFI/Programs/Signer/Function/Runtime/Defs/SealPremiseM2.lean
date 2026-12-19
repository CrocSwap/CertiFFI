/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2

/-!
# D2633. The M2 heap premise on executions from the seal

The signer instance supplies X and the indexed projection of the same deployment
before the heap model is chosen. X describes the cut alone. The projection must
cover the supplied suffix executions, including the cut at index zero. Neither
parameter is chosen by the heap premise. A concrete use must bind both to the
shared seal definitions and establish coverage separately.

Only the source of a call has to occur in a projected view. Safety still covers
every qualifying CallStep out of that source and every positive RunUntil from
the resulting entry. Integrity still applies at every qualifying card entry.
-/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal
open IsaWitness.Std.UserView.Abi CertiFFI.Card.Runtime
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard OSWitness.Linux
open CertiFFI.Card.OS.Standard.Call OSWitness.Standard.Call
open IsaWitness.Std (State)
open Sail (SailReal)
set_option autoImplicit false

/-- Same machine and kernel boundary at the cut and matching indices thereafter.
The suffix execution starts at the seal, without a launch prefix. -/
def ReachedM2 (r : LaunchRecord) (real : Type) [SailReal real]
    (D : DeploymentConstraints r.os) (X : LaunchRecord → LinuxK → State → Prop)
    (project : RealRun → LinuxK → State → List State → List LinuxK → Prop)
    (st : CallSt LinuxK) : Prop :=
  ∃ x, D.Executes x ∧ ∃ k₀ s₀ ys ks, X r k₀ s₀ ∧ project x k₀ s₀ ys ks ∧
    prevState x r.main ys 0 = some s₀ ∧ ks[0]? = some k₀ ∧
    ∃ i s k, prevState x r.main ys i = some s ∧ ks[i]? = some k ∧ st = .running k s ∧
      s.regs.PSTATE.EL = 0#2 ∧ LaunchMatches r k s

/-- At the same reached boundary require the original PC, code and argument block. -/
def EntriesIsCanonical (r : LaunchRecord) (real : Type) [SailReal real]
    (D : DeploymentConstraints r.os) (X : LaunchRecord → LinuxK → State → Prop)
    (project : RealRun → LinuxK → State → List State → List LinuxK → Prop)
    (st : CallSt LinuxK) (blocks : List (IsaWitness.Std.UserView.Abi.VA × Nat)) : Prop :=
  ReachedM2 r real D X project st ∧ (callProj r.os st).pc = r.base + isCanonicalOff ∧
    CodeAt (callProj r.os st) (r.base + isCanonicalOff) isCanonicalCode ∧
    blocks = [((callProj r.os st).gpr 0, 72)]

/-- One sound model over all projected suffixes from X. The allocation and free
contracts, layout, kernel writes, stack bound and integrity are those of D2625. -/
def leanHeapPremiseM2 (r : LaunchRecord) (real : Type) [SailReal real]
    (D : DeploymentConstraints r.os) (X : LaunchRecord → LinuxK → State → Prop)
    (project : RealRun → LinuxK → State → List State → List LinuxK → Prop) : Prop :=
  CalledHeapPremise (CallStep r.os real D (r.tidOf r.main)) (callProj r.os) (callContent r.os)
    (KWof r) (Resvof r) Terminal (ReachedM2 r real D X project) (Lof r)
    (r.base + allocOff) (r.base + freeOff) 40 8192 (EntriesIsCanonical r real D X project)

end CertiFFI.Programs.Signer.Runtime.Seal
end
