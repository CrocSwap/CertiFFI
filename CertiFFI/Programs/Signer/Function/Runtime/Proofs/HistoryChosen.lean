/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.HistoryFootprint
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.ContractNonvacuous
public import CertiFFI.Programs.Signer.Function.Card.ContractC4Proofs

public section
namespace CertiFFI.Programs.Signer.Runtime
open CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Programs.Signer.Function.Card.ContractRepack
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

/-- On the very view in the non-vacuity claim, any top-byte alias of a
registered kernel field must fail at least one raw footprint check.
The enlarged window need not be the program's card window. -/
theorem ContractBodyAt.excludes_alias {vvar vdso b : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {L : Launcher} {Pin : RealRun → LinuxK → List State → Prop}
    {P : CertiFFI.Abi.ProgramFacts} {F : VA → Prop}
    {x : RealRun} {k0 k : LinuxK} {ys : List State} {ks : List LinuxK} {i : Nat} {s : State}
    (body : ContractBodyAt vvar vdso fa D tidOf main L Pin x k0 ys ks)
    (foot : FootprintOK vvar F)
    (behaviour : ProgBehaviour vvar vdso fa Rat D tidOf main L b P F)
    (entry : CardEntryAt vvar vdso fa Rat D tidOf main b P F x ys ks i s k)
    (a : VA × Nat × BitVec 32) (reg : k.rseqReg (tidOf main) = some a)
    (va : VA) (low : va.getLsbD 55 = false) (v : ¬ InBuffers [⟨vvar, vvarLen⟩] va)
    (raw : ¬ InBuffers (linuxRseq a.1).kernelFields va) (stack : ¬ k.stackReserve va)
    (lazy : ¬ k.lazyFree va) : ¬ InBuffersT (linuxRseq a.1).kernelFields va := by
  have ok := admissible_of_behaviour vvar vdso fa Rat D tidOf main L b P F foot behaviour
    x ys ks i s k entry
  have extra := ok.extend_footprint va low v (by
    intro a' reg'
    cases Option.some.inj (reg.symm.trans reg')
    exact raw) stack lazy
  obtain ⟨_, _, hs, el, hk, card⟩ := entry
  have win := body.2.2 {cardWin b P F with F := fun _ w => F w ∨ w = va}
    i s k hs el hk card extra
  exact ((win.1 k hk).1.rseq a reg).2 va (.inr rfl)

end CertiFFI.Programs.Signer.Runtime
end
