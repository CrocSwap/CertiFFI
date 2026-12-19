/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.LdpScope

/-!
# `Release.TwoRun.LdpReadFactsDef`: what a signed-offset `LDP` word's paired read needs of a state

`LdpReadFacts pubMem x s`: at the word's own start state `s`, the pair's VA `ldpVA x s.regs` is in
the read scope (`LdpScope`), data memory is backed, the walk descriptors are disjoint from read
PAs, `FEAT_LSE2` holds, the VA is below `2^55`, and its 16 bytes are readable at EL0 over Normal
leaves. Definition only; the frames and `hcall` are in `Release.TwoRun.LdpReadFacts`.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk
set_option autoImplicit false

/-- The per-state facts of an `LDP` word's paired read, at the word's start state. -/
def LdpReadFacts (pubMem : Nat → Prop) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
    (s : State) : Prop :=
  IsaWitness.Release.TwoRun.LdpScope.LdpScope pubMem (ldpVA x s.regs) s ∧ DataMemoryBacked s ∧
  IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s ∧ featureAt s.regs .FEAT_LSE2 = true ∧
  (ldpVA x s.regs).toNat + 16 ≤ 2 ^ 55 ∧
  (∀ i < 16, (el0ReadByte? s (ldpVA x s.regs + BitVec.ofNat 64 i)).isSome) ∧
  (∀ i < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf s
    (ldpVA x s.regs + BitVec.ofNat 64 i))

end CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
