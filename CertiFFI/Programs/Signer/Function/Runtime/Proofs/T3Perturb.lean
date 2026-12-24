/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Join
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Seal

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

namespace Control

/-- C2. A single differing byte anywhere in any PT_LOAD refutes the image
on this exact launch state. -/
theorem wrongImage {r : LaunchRecord} {k : LinuxK} {s : State}
    {seg : Nat × Nat × Nat × String} {j : Nat}
    (hs : seg ∈ SignerImage.segments) (hj : j < seg.2.1)
    (bad : CertiFFI.Card.OS.Standard.Call.callContent r.os (.running k s) (r.base + BitVec.ofNat 64 (seg.1 + j)) ≠
      hexByteAt seg.2.2.2 j) : ¬ ImageAtLaunch r k s := fun h => bad (h.1 seg hs j hj)

/-- C3. An environment-only register change cannot witness the required chain.
One failed choice does not rule out another existential view. -/
theorem envPC {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {k k' : O.K} {s t : State} (before : s.regs._PC = 0) (after : t.regs._PC = 1) :
    ¬ EnvChain O D tid k s k' t := by
  intro h
  induction h with
  | done eq =>
    rw [← eq.1, before] at after
    exact (by decide : (0#64 : BitVec 64) ≠ 1) after
  | env eq _ regs _ _ ih =>
    exact ih (by rw [regs, ← eq.1, before]) after
  | arrive eq arrives _ ih =>
    obtain ⟨_, rfl⟩ := arrives
    exact ih (by rw [eq.1] at before; exact before) after

end Control

end CertiFFI.Programs.Signer.Runtime.T3
