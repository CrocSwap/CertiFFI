/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Joint

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

namespace Control
variable {p : Pair}

/-- C1. Pair stores Setup once, so its type enforces shared launch paths.
This projection check holds independently of the Joint predicate. -/
theorem cross {a b : Setup} (different : a.path ≠ b.path) :
    ¬ ∃ q : Pair, q.Joint ∧ q.a = a ∧ q.a = b := by
  rintro ⟨q, _, ea, eb⟩
  exact different (congrArg Setup.path (ea.symm.trans eb))

theorem otherPath (a : Setup) :
    ¬ ∃ q : Pair, q.Joint ∧ q.a = {a with path := [0]} ∧ q.a = {a with path := [1]} :=
  cross (by change ([0] : List UInt8) ≠ [1]; decide)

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

/-- C4. Each of the seven wrong bits independently contradicts Joint. -/
theorem bits (q : Pair) :
    let s := q.h.launch
    let t := s.regs.bank_BitVec_64 .TCR_EL2
    let b := s.regs.bank_BitVec_64 .TCR2_EL2
    let a := s.regs.bank_BitVec_64 .SCTLR_EL2
    (t.getLsbD 39 = false → ¬ q.Joint) ∧ (t.getLsbD 40 = false → ¬ q.Joint) ∧
    (b.getLsbD 11 = true → ¬ q.Joint) ∧ (a.getLsbD 31 = false → ¬ q.Joint) ∧
    (a.getLsbD 30 = false → ¬ q.Joint) ∧ (a.getLsbD 27 = false → ¬ q.Joint) ∧
    (a.getLsbD 13 = false → ¬ q.Joint) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro bad h <;>
    obtain ⟨ha,hd,hf,ia,ib,da,db⟩ := h.1.2.1.2.1.1.2.2 <;>
    first | rw [bad] at ha | rw [bad] at hd | rw [bad] at hf | rw [bad] at ia |
      rw [bad] at ib | rw [bad] at da | rw [bad] at db
  all_goals contradiction

/-- C5. Setting mlockedAll only after a card cycle cannot repair a missing
lock at the first return. A prior good kernel record is allowed. -/
theorem late (bad : p.h.kS.mlockedAll = false) : ¬ p.Joint := by
  rintro ⟨⟨_, ⟨_, _, ⟨kernel, _⟩, _⟩, _⟩, _⟩
  exact (by decide : false ≠ true) (bad.symm.trans kernel.2.2.1)

theorem early {i : Nat} {c : CycleObs} (lt : i < p.h.pos)
    (obs : p.P.obs p.h.x i = some c) (hit : c.pc = p.marker) : ¬ p.Joint :=
  fun h => h.1.2.1.1.2.2.1.2 i lt c obs hit

/-- C6. If every candidate passes the same pointer twice, no distinct-address
exercise is possible. Equality of the scalar values is allowed. -/
theorem alias (bad : ∀ i e, sufPrev p.a.r.main p.h.atSeal.start p.h.seq i = some e →
    (CertiFFI.Card.OS.Standard.abiView (userSide e)).gpr 0 = (CertiFFI.Card.OS.Standard.abiView (userSide e)).gpr 1) : ¬ p.Joint := by
  rintro ⟨⟨_, ⟨_, _, _, _, _, _, exercise⟩, _⟩, _⟩
  obtain ⟨i, e, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he, _, entry, ne, _⟩ :=
    exercise
  exact ne (entry.x0.symm.trans ((bad i e he).trans entry.x1))

end Control

end CertiFFI.Programs.Signer.Runtime.T3
