/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.InstructionFacts.Common.Data0
public import CertiFFI.Card.Rules.Release.TwoRun.SecKeep
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CoreFrame

/-!
# `Release.TwoRun.WalkNonPubFrame`: the walk registers outside the public set, kept by each write

For an invariant carrying `WalkNonPubEq r₀ s.regs` (`LdpWord.LdpStepInv.walkBase`): the relation is
reflexive and transitive, and it is kept by unchanged registers (draw occurrences, a leaf
access-flag update, any memory write), a `SEE` write, and an `X[d]` write; none of them touches
the walk-read banks outside the public set.
Not a CT0 claim.
-/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Rules.Release.TwoRun.WalkNonPubFrame
open IsaWitness.Release.TwoRun
set_option autoImplicit false

theorem walkNonPubEq_refl (r : Regs) : WalkNonPubEq r r :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem walkNonPubEq_trans {a b c : Regs} (h1 : WalkNonPubEq a b) (h2 : WalkNonPubEq b c) :
    WalkNonPubEq a c :=
  ⟨fun reg h => (h1.b64 reg h).trans (h2.b64 reg h), h1.vttbr.trans h2.vttbr,
    h1.dbgprcr.trans h2.dbgprcr, h1.dbgosdlr.trans h2.dbgosdlr, h1.gicc.trans h2.gicc,
    h1.spePend.trans h2.spePend, h1.speVal.trans h2.speVal, h1.gicAct.trans h2.gicAct,
    h1.gicPend.trans h2.gicPend, h1.dbgen.trans h2.dbgen, h1.spiden.trans h2.spiden,
    h1.rlpiden.trans h2.rlpiden, h1.rtpiden.trans h2.rtpiden, h1.aes.trans h2.aes,
    h1.ps.trans h2.ps⟩

/-- Unchanged registers (draw occurrences, a leaf update, a memory write). -/
theorem walkNonPubEq_sameRegs {r₀ : Regs} {s t : State} (hr : t.regs = s.regs)
    (h : WalkNonPubEq r₀ s.regs) : WalkNonPubEq r₀ t.regs := by
  rw [hr]; exact h

/-- A `SEE` write. -/
theorem walkNonPubEq_seeSet (r : Regs) (v : Int) : WalkNonPubEq r (Register.SEE.set v r) :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An `X[d]` write. -/
theorem walkNonPubEq_writeX64 (r : Regs) (d : BitVec 5) (x : BitVec 64) :
    WalkNonPubEq r (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x r) := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split
  · exact walkNonPubEq_refl r
  · exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kept from `s` to each written state, through `trans`. -/
theorem walkNonPubEq_seeSet' {r₀ : Regs} (s : State) (v : Int) (h : WalkNonPubEq r₀ s.regs) :
    WalkNonPubEq r₀ (Register.SEE.set v s.regs) :=
  walkNonPubEq_trans h (walkNonPubEq_seeSet s.regs v)

theorem walkNonPubEq_writeX64' {r₀ : Regs} (s : State) (d : BitVec 5) (x : BitVec 64)
    (h : WalkNonPubEq r₀ s.regs) :
    WalkNonPubEq r₀ (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs) :=
  walkNonPubEq_trans h (walkNonPubEq_writeX64 s.regs d x)

end CertiFFI.Card.Rules.Release.TwoRun.WalkNonPubFrame
