/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Cycle.Export.UserReadMapping

public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.CT0AluCard
open IsaWitness.Std IsaWitness.Release.Export.ReadReadyView IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false

/-- The EL0 views (configuration, read and fetch translations, code bytes, normal leaves,
descriptor separation) are the same at `t` as at `s`. -/
structure ViewKeep (s t : State) : Prop where
  cfg : ∀ x, Translate.cfgAt t x = Translate.cfgAt s x
  readPA : ∀ x, Translate.el0ReadPA? t x = Translate.el0ReadPA? s x
  readByte : ∀ x, Translate.el0ReadByte? t x = Translate.el0ReadByte? s x
  code : ∀ (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8), CodeAtPC s pc b0 b1 b2 b3 →
    CodeAtPC t pc b0 b1 b2 b3
  leaf : ∀ x, NormalLeaf s x → NormalLeaf t x
  fetch : ∀ x, (Translate.el0FetchPA? s x).isSome → (Translate.el0FetchPA? t x).isSome
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s →
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint t

open Sail ArmFull IsaWitness.Std.TwoRun IsaWitness.ModelIface.Model
/-- The closure record of an ALU word with destination `d` (single-run, relative; no pairs). -/
structure AluStepInv (I : State → Prop) (d : BitVec 5) : Prop where
  occ : SInvOccIndep I
  see : ∀ (v : Int) (s : State), I s → I { s with regs := Register.SEE.set v s.regs }
  wx : ∀ (v : BitVec 64) (s : State), I s →
    I { s with regs := IsaWitness.Std.Forms.AddSubShift.writeX64 d v s.regs }
  user : ∀ s, I s → Debug.UserCtx s
  off : ∀ s, I s → Debug.Off s
  btype : ∀ s, I s → s.regs.PSTATE.BTYPE = 0#2
  impl : ∀ s, I s → ImplementationParametersWellFormed s.regs
  census : ∀ s, I s → CensusReady s.regs

end CertiFFI.Card.Rules.Release.Export.CT0AluCard
