/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.Rules.Release.Export.ReadReadyView
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycle

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Card
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
set_option autoImplicit false

/-- The reference translation configuration and system registers of the process map. -/
structure MapRef where
  cfg0 : BitVec 64 → Option Translate.Cfg
  sys0 : Regs

/-- Every byte of `[va, va + n)` is untagged (below `2^55`). -/
def LowRange (va : BitVec 64) (n : Nat) : Prop :=
  ∀ j < n, KitMem.Untagged (va + BitVec.ofNat 64 j)

/-- Every byte of `[va, va + n)` is EL0-writable. -/
def WritableRange (s : State) (va : BitVec 64) (n : Nat) : Prop :=
  ∀ j < n, (Translate.el0Write? s (va + BitVec.ofNat 64 j)).isSome

/-- **The process map invariant** (D2497, pipeline/concurrency): descriptor reads disjoint, the
configuration and system registers the reference's, EL0-writable low ranges unaliased (tag-aware
`KitMem.WriteNoAlias`, TBI0 = 1), EL0-readable low bytes on Normal leaves (no Device mapping at
EL0). Its preservation by every cycle is part of the S2.5 row. -/
def MapInv (R : MapRef) (s : State) : Prop :=
  IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s) ∧
    (∀ q, Translate.cfgAt (seeReset s) q = R.cfg0 q) ∧ Agree sysLocs R.sys0 (seeReset s).regs ∧
    (∀ va n, LowRange va n → WritableRange (seeReset s) va n →
      KitMem.WriteNoAlias (seeReset s) va n) ∧
    (∀ va, KitMem.Untagged va → (Translate.el0ReadPA? (seeReset s) va).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) va)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Card
