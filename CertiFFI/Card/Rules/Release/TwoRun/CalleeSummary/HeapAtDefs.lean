/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.BaseDefs
public import CertiFFI.Card.Rules.Release.Export.KitMemDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.ModelIface.Model IsaWitness.Std
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- The ported machine view of `s` with bytes `m`. -/
def machOf (s : State) (m : ByteMap) : Rep.Mach := ⟨m, s.regs.gpr⟩

/-- Every address of `F` is a low (TTBR0) virtual address with a zero TBI tag
(`KitMem.Untagged`, D2473: a scope limit; tagged heap pointers are outside the summaries). -/
def LowVAs (F : BitVec 64 → Prop) : Prop := ∀ x, F x → IsaWitness.Release.Export.KitMem.Untagged x

/-- `R` holds at `s` on `F`: some byte map mirrors `s`'s EL0 view on `F` and satisfies `R`. -/
def HoldsAt (R : Rep.Mach → Prop) (F : BitVec 64 → Prop) (s : State) : Prop :=
  ∃ m, Mirrors s m F ∧ R (machOf s m)

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
