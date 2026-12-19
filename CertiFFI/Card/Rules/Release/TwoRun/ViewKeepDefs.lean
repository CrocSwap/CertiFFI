/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Cycle.Export.UserReadMapping

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)
set_option autoImplicit false

/-- `t` keeps `s`'s EL0 views. -/
structure ViewKeep (s t : State) : Prop where
  cfg : ∀ x, cfgAt t x = cfgAt s x
  readPA : ∀ x, el0ReadPA? t x = el0ReadPA? s x
  readByte : ∀ x, el0ReadByte? t x = el0ReadByte? s x
  code : ∀ (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8), CodeAtPC s pc b0 b1 b2 b3 →
    CodeAtPC t pc b0 b1 b2 b3
  leaf : ∀ x, NormalLeaf s x → NormalLeaf t x
  fetch : ∀ x, (el0FetchPA? s x).isSome → (el0FetchPA? t x).isSome
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s →
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint t

end CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
