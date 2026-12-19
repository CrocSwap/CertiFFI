/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main.TraceMemory
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.Rules.Release.Export.ReadReadyView

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false

/-- Segment A's per-cycle invariant. -/
structure Inv (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop where
  gpr : s.regs.gpr = e.gAt k
  sp : s.regs.SP_EL0 = e.spAt k
  sys : Agree sysLocs (seeReset s0).regs (seeReset s).regs
  /-- The trajectory view, on untagged addresses (D2473). -/
  view : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.viewAt k q
  code : Step.CodeImg (seeReset s) e.pc0 codeLen img
  rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2,
    (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  cfg : ∀ q, cfgAt (seeReset s) q = cfgAt (seeReset s0) q
  /-- At the `b.eq` (step 12) the condition holds: the guard's `tst` left `Z = 1`. -/
  eq : k = 12 →
    IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = true
  /-- The memory frame since the entry (D2473). -/
  fr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
    el0ReadByte? (seeReset s) q = el0ReadByte? (seeReset s0) q

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main
