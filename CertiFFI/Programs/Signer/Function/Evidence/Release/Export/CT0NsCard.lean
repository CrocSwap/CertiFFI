/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
public import CertiFFI.Card.Rules.Release.TwoRun.SBridge

/-!
# `IsaWitness.Release.Export.CT0NsCard`: carrying `NonSecureCycle` through CT0 words (D2122 T6 (2c))

Card-vocabulary pieces for carrying the chip's `NonSecureCycle` (RME off, EL3 present,
`SCR_EL3.NS` set) through the CT0 word steps. It reads only `FeatureImpl` and `SCR_EL3`.
* `nonSecure_seeSet`, `nonSecure_writeX64`: the `SEE` write and an X-register write keep it.
* `nonSecure_retFrame`: a RET step's frame keeps it (`retFp` misses `SCR_EL3`).
* `aluStepInv_and`: `CT0AluCard.AluStepInv` is closed under conjunction with an invariant kept
  by the `SEE` write and the destination write (`Release.TwoRun.AluWord.AluStepInv.and`).
* `spairM_diag_ok`, `spairM_diag_err`: an `SPairM` read on the pair `(s, s)` (`slow_refl`): from
  a start state in the label, every ok result is in the success label and every error state in the
  error label. With a word card instantiated at `I ∧ NonSecureCycle`, these give the single-run
  keep of `NonSecureCycle` on ok and error runs.
Not a CT0 claim.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0NsCard
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Forms IsaWitness.Forms.TwoRun
set_option autoImplicit false

theorem nonSecure_seeSet {r : Regs} (v : Int) (h : NonSecureCycle r) :
    NonSecureCycle (Register.SEE.set v r) := h

theorem nonSecure_writeX64 {r : Regs} (d : BitVec 5) (v : BitVec 64) (h : NonSecureCycle r) :
    NonSecureCycle (Impl.Forms.AddSubShift.writeX64 d v r) := by
  obtain ⟨g, hg⟩ := CT0AluCard.writeX64_eq d v r
  rw [hg]; exact h

theorem nonSecure_retFrame {s t : State} (hf : CT0RetCard.RetFrame s t)
    (h : NonSecureCycle s.regs) : NonSecureCycle t.regs := by
  have eF := CT0RetCard.retFrame_featureAt hf
  have eS := CT0RetCard.retFrame_bank64 hf .SCR_EL3 (by decide)
  obtain ⟨a, b, c⟩ := h
  refine ⟨(eF _).trans a, ?_, ?_⟩
  · simpa only [haveEL, eF] using b
  · simpa only [Register.SCR_EL3, Regs.ref_BitVec_64, eS] using c

theorem aluStepInv_and {I J : State → Prop} {d : BitVec 5} (hI : CT0AluCard.AluStepInv I d)
    (occ : SInvOccIndep J)
    (see : ∀ (v : Int) (s : State), J s → J { s with regs := Register.SEE.set v s.regs })
    (wx : ∀ (v : BitVec 64) (s : State), J s →
      J { s with regs := Impl.Forms.AddSubShift.writeX64 d v s.regs }) :
    CT0AluCard.AluStepInv (fun s => I s ∧ J s) d :=
  CT0AluCard.AluStepInv.ofInt (IsaWitness.Release.TwoRun.AluWord.AluStepInv.and hI.toInt occ see wx)

theorem spairM_diag_ok {ε α : Type} {er : Event → Event} {S Se S' : SLab}
    {V : α → α → Prop} {m : EStateM ε State α}
    {s t : State} {a : α}
    (h : SPairM er S Se S' V m m) (hi : S.lab.inv s.regs) (hs : S.sinv s)
    (hr : m s = .ok a t) : S'.sinv t := by
  have hp := h s s (CertiFFI.Card.Rules.Release.TwoRun.slow_refl hi hs)
  unfold SPairAt at hp
  rw [hr] at hp
  exact hp.2.2.2.1

theorem spairM_diag_err {ε α : Type} {er : Event → Event} {S Se S' : SLab}
    {V : α → α → Prop} {m : EStateM ε State α}
    {s t : State} {e : ε}
    (h : SPairM er S Se S' V m m) (hi : S.lab.inv s.regs) (hs : S.sinv s)
    (hr : m s = .error e t) : Se.sinv t := by
  have hp := h s s (CertiFFI.Card.Rules.Release.TwoRun.slow_refl hi hs)
  unfold SPairAt at hp
  rw [hr] at hp
  exact hp.2.2.2.1

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0NsCard
