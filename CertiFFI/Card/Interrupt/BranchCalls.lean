/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReplayAt

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Register changes before a profiling call in the integer branch programs. -/
inductive BranchRegs (r₀ : Regs) : Regs → Prop where
  | see (i : Int) : BranchRegs r₀ (Register.SEE.set i r₀)
  | link {r} (addr : BitVec 64) : BranchRegs r₀ r → BranchRegs r₀ (Register.R30.set addr r)
  | clear {r} : BranchRegs r₀ r → BranchRegs r₀ (Register.BTypeNext.set 0#2 r)
  | kind {r} (bt : BranchType) : BranchRegs r₀ r → BranchRegs r₀ (Register.Branchtypetaken.set bt r)

/-- The two targets are unrelated on the not-taken path. -/
structure BranchCalls (Rel : State → State → Prop) (rr ar : Regs) : Prop where
  spe : ∀ s : State, BranchRegs rr s.regs → ∀ tg bt c tk,
    ∃ t, (Call.profile (.speBranch tg bt c tk)).run s = .ok () t
  spePair : ∀ s a : State, BranchRegs rr s.regs → BranchRegs ar a.regs → Rel s a →
    ∀ tg tg' bt c tk t, (Call.profile (.speBranch tg bt c tk)).run s = .ok () t →
    ∃ b, (Call.profile (.speBranch tg' bt c tk)).run a = .ok () b ∧ Rel t b

end CertiFFI.Card.Interrupt.Replay
end
