/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0TrivialLabel
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0NsCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCardWitness

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0NsCard
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Forms IsaWitness.Forms.TwoRun
set_option autoImplicit false

/-! ### D2049 witnesses -/

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness

theorem nonSecure_seeSet_witness : ∃ (r : Regs) (_v : Int), NonSecureCycle r :=
  ⟨_, 0, (chip true).nonSecure⟩

theorem nonSecure_writeX64_witness :
    ∃ (r : Regs) (_d : BitVec 5) (_v : BitVec 64), NonSecureCycle r :=
  ⟨_, 0, 0, (chip true).nonSecure⟩

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWordWitness in
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal in
/-- A real RET-step frame from `stK true` (the SEE reset to `st0 true`), with the chip's
`NonSecureCycle` there. -/
theorem nonSecure_retFrame_witness :
    ∃ s t, CT0RetCard.RetFrame s t ∧ NonSecureCycle s.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
  refine ⟨stK true, st0 true, ⟨?_, ?_, ?_⟩, (chip true).nonSecure⟩
  · dsimp only [st0]
  · dsimp only [st0]
    exact IsaWitness.ModelIface.Step.Export.GprsScope.stepReady_See _ (-1) (retBase_stK true).1
  · dsimp only [st0]
    exact RestoreComposeMono.Facts.restore_frame_mono
      (A := [.bInt .SEE]) (by decide)
      (CertiFFI.Card.Rules.Release.Export.CycleKeepsUser.seeSet_restore (-1) _)

/-- `AluBase` with `NonSecureCycle`: the internal ALU invariant record and its closure facts. -/
theorem aluStepInv_and_witness :
    ∃ (I J : State → Prop) (d : BitVec 5), CT0AluCard.AluStepInv I d ∧ SInvOccIndep J ∧
      (∀ (v : Int) (s : State), J s → J { s with regs := Register.SEE.set v s.regs }) ∧
      ∀ (v : BitVec 64) (s : State), J s →
        J { s with regs := Impl.Forms.AddSubShift.writeX64 d v s.regs } :=
  ⟨_, fun s => NonSecureCycle s.regs, 0,
    CT0AluCard.AluStepInv.ofInt (IsaWitness.Release.TwoRun.AluWord.aluBase_stepInv 0),
    fun _ _ h => h, fun v _ h => nonSecure_seeSet v h, fun v _ h => nonSecure_writeX64 _ v h⟩

theorem spairM_diag_ok_witness :
    ∃ (ε α : Type) (er : Event → Event) (S Se S' : SLab) (V : α → α → Prop)
      (m : EStateM ε State α) (s t : State) (a : α),
      SPairM er S Se S' V m m ∧ S.lab.inv s.regs ∧ S.sinv s ∧ m s = .ok a t :=
  ⟨Unit, Unit, id, trivLab, trivLab, trivLab, Eq, pure (), stK true, stK true, (),
    fun _ _ h => SPairAt.pure rfl h, trivial, trivial, rfl⟩

theorem spairM_diag_err_witness :
    ∃ (ε α : Type) (er : Event → Event) (S Se S' : SLab) (V : α → α → Prop)
      (m : EStateM ε State α) (s t : State) (e : ε),
      SPairM er S Se S' V m m ∧ S.lab.inv s.regs ∧ S.sinv s ∧ m s = .error e t :=
  ⟨Unit, Unit, id, trivLab, trivLab, trivLab, Eq, throw (), stK true, stK true, (),
    fun _ _ h => ⟨rfl, SameObs.nil rfl rfl, h⟩, trivial, trivial, rfl⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0NsCard
