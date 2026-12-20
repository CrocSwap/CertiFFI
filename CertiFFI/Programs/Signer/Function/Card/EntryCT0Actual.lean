/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Run
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Obs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Actual
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Initial
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.TraceBinding

/-! # CT0 entry card, part (b): actual runs, and the contract

Each actual first return of an X entry is classified against its uninterrupted reference
(`simulateC`). Every retiring step is synchronised with its reference step, so its PC is that
step's PC. The reference is the comparator line. So the retired-PC sequence of every actual
first return is `start + 4j` for `j < 35`, which the two X entries share (D2795). -/

@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Standard.SealHardware
open IsaWitness.Std (State)
open IsaWitness.Std.Leak
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open IsaWitness.Std.Cycle (UserCycle)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt (MachineProfile)
set_option autoImplicit false

private theorem pcOfEL {s : State} (el : s.regs.PSTATE.EL = 0#2) : (userRegs s).pc = s.regs._PC := by
  simp only [userRegs, IsaWitness.Std.UserView.projRegs, el, beq_self_eq_true, ite_true]

variable {r : LaunchRecord}

/-- One side: every actual first return retires the 35 words of the line, in order. -/
theorem sidePCs {e : LArgs} {k : LinuxK} {s : State} {M : RealSys}
    {D : DeploymentConstraints r.os} {C : IsaWitness.Std.MemModel.ChipMemConfig}
    (x : XL r e k s ∧ OnCore s) (access : InitialAccess r k s) (phys : Physical r D M C s)
    (top : Orig OEL0 OTT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit))
    {xs : List RunStep} {ls : List (Option CycleObs × V1ProcessFrame.Source)}
    (rf : RealFirst M k s e.ret xs ls) :
    progPCs xs ls = (List.range 35).map
      (fun j => ltbImg.start r.base + BitVec.ofNat 64 (4 * j)) := by
  have live := phys.bind x.2 top
  obtain ⟨xl, _, chip⟩ := x
  obtain ⟨cfg, cover⟩ := xl.initial chip access
  obtain ⟨ks, l, t, path, fetch, done, first⟩ := rf
  have actual := live.project path fetch
  obtain ⟨ps, rk, ro, z, ref, -, ret, early, -⟩ := lessThanBit r e k s xl
  have moves := refMoves xl ref ret early
  obtain ⟨m, -, -⟩ := simulateC actual done first ref ret early moves
    ((coverage_iff_supported ref ret early).mp cover) cfg cfg ⟨rfl, fun _ _ => .inl rfl⟩
  obtain ⟨len, each⟩ := refIndexed xl ref ret early
  have obs : ∀ p l st o q e', p ∈ ps →
      CommitAt r D (SignerFootprint r) (entryConfig r (SignerFootprint r) (MachineProfile s))
        k p l st o q e' → st.pre.regs._PC = p.pre.regs._PC := by
    intro p l st o q e' mem c
    obtain ⟨-, -, -, el, near, -⟩ := c
    obtain ⟨j, hj', hp⟩ := List.mem_iff_getElem.mp mem
    have pre := (each j hj').1
    rw [hp] at pre
    have pel : p.pre.regs.PSTATE.EL = 0#2 := runG_end_el pre xl.env.level
    rw [← pcOfEL el, ← pcOfEL pel, near.regs]
  rw [progPCs_of_cmatch m obs]
  exact refPCs xl ref ret early

/-- **CT0 (b)**: equal retired-PC sequences on every pair of actual first returns. -/
theorem ct0Actual {k₁ k₂ : LinuxK} {s₁ s₂ : State} {e₁ e₂ : LArgs}
    (X : CT0X r k₁ k₂ s₁ s₂ e₁ e₂) :
    ∀ (M : RealSys) (D : DeploymentConstraints r.os)
      (C : IsaWitness.Std.MemModel.ChipMemConfig),
    Physical r D M C s₁ → Physical r D M C s₂ →
    Orig OEL0 OTT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit) →
    ∀ xs₁ ls₁ xs₂ ls₂, RealFirst M k₁ s₁ e₁.ret xs₁ ls₁ → RealFirst M k₂ s₂ e₂.ret xs₂ ls₂ →
      progPCs xs₁ ls₁ = progPCs xs₂ ls₂ := by
  intro M D C ph₁ ph₂ top xs₁ ls₁ xs₂ ls₂ rf₁ rf₂
  rw [sidePCs X.left X.access.1 ph₁ top rf₁, sidePCs X.right X.access.2 ph₂ top rf₂]

/-- **CT0**: the contract for every X pair. -/
theorem ct0Contract {k₁ k₂ : LinuxK} {s₁ s₂ : State} {e₁ e₂ : LArgs} :
    CT0Contract r k₁ k₂ s₁ s₂ e₁ e₂ :=
  fun X => ⟨ct0Uninterrupted X, ct0Actual X⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
