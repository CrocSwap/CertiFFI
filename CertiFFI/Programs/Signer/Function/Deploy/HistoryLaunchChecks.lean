/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Deploy.HistoryLaunch

namespace CertiFFI.Programs.Signer.Function.Deploy.HistoryLaunchChecks
open CertiFFI.Abi CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

example (P : ProgramFacts) (h : P.span = 4096) :
    LaunchOK 4096#64 P ∧ ¬ LaunchOK 4097#64 P ∧ ¬ LaunchOK 140737488351232#64 P := by
  refine ⟨launchOK_of_pages (page := 1) (extent := 4096) (Nat.le_of_eq h) (by decide), ?_, ?_⟩
  · intro bad
    exact (by decide : ¬ (4097#64).toNat % 4096 = 0) bad.1
  · intro bad
    have bound := bad.2
    rw [h] at bound
    exact (by decide : ¬ (140737488351232#64).toNat + 4096 < 2 ^ 47) bound

variable {vvar vdso b va : OSWitness.Machine.VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {k : LinuxK} {s : State} {P : ProgramFacts} {byte other : BitVec 8}

/-- Even correct backing cannot hide a conflicting resident byte. -/
example (expected : P.stored b va = some byte) (resident : (userSide s).mem va = some other)
    (wrong : other ≠ byte) : ¬ ImageAtLaunchP vvar vdso fa b P k s := by
  intro h
  have got := h.1 va byte expected
  change ((userSide s).mem va <|> k.stored va) = some byte at got
  rw [resident] at got
  exact wrong (Option.some.inj got)

/-- Nonresident bytes still require correct backing. -/
example (expected : P.stored b va = some byte) (absent : (userSide s).mem va = none)
    (wrong : k.stored va ≠ some byte) : ¬ ImageAtLaunchP vvar vdso fa b P k s := by
  intro h
  have got := h.1 va byte expected
  change ((userSide s).mem va <|> k.stored va) = some byte at got
  rw [absent] at got
  exact wrong got

/-- A different PC can make LaunchPin alone true for an impossible image. -/
example {main : Nat} {x : RealRun} {tidOf : Nat → Nat}
    (init : OSWitness.Deploy.LaunchK (linuxOS vvar vdso fa) tidOf main x k)
    (start : x.start main = some s) (wrong : s.regs._PC ≠ b)
    (ys : List State) (ks : List LinuxK) :
    LaunchPin vvar vdso fa main b (fun _ _ => False) x k ys ks ∧
    ¬ (s.regs._PC = b ∧ LaunchPin vvar vdso fa main b (fun _ _ => False) x k ys ks) := by
  refine ⟨?_, fun h => wrong h.1⟩
  intro t ht pc
  change (x.start main).map (fun a => {a with mem := x.init}) = some t at ht
  simp only [start, Option.map_some, Option.some.injEq] at ht
  subst t
  have el := launch_el0 init start
  have hpc := CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc {s with mem := x.init} el
  exact wrong (hpc.symm.trans pc)

end CertiFFI.Programs.Signer.Function.Deploy.HistoryLaunchChecks
