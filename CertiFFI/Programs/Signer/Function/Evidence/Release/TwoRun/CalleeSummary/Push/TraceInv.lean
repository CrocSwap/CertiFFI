/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.TraceMemory

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option autoImplicit false

/-- **The push trace invariant** at step `k` from the call entry `s0`. -/
structure Inv (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop where
  gpr : s.regs.gpr = e.gAt k
  sp : s.regs.SP_EL0 = e.spAt k
  vlow : ∀ i : Fin 32, (s.regs._Z[i]).extractLsb' 0 128 = (s0.regs._Z[i]).extractLsb' 0 128
  extra : SvebM1b.ExtraKept s0.regs s.regs
  sys : Agree sysLocs (seeReset s0).regs (seeReset s).regs
  /-- The trajectory view, on untagged addresses (D2473: at a tagged twin of a written byte
  the store frame says nothing). -/
  view : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.viewAt k q
  code : Step.CodeImg (seeReset s) e.pc0 codeLen img
  rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2,
    (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  cfg : ∀ q, cfgAt (seeReset s) q = cfgAt (seeReset s0) q
  ls : k = 7 → IsaWitness.Forms.Impl.Forms.Conditional.holds 9#4 s.regs.PSTATE = true
  eq : k = 10 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = true
  /-- The memory frame since the entry (D2473): every low byte that is no tagged twin of a
  store byte reads as at the entry. -/
  fr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
    el0ReadByte? (seeReset s) q = el0ReadByte? (seeReset s0) q

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
