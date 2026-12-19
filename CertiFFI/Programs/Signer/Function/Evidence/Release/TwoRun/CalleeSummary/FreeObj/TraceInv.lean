/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.TraceMemory

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option autoImplicit false

/-- The flag conditions at the five `b.cond`: `b.le` taken (3), `b.eq` not (5), `b.ne` taken (7);
in `mi_free`, `b.ne` not (21); `Z = 0` from `subs` (26) carried over the `str` (27) to the
`b.eq` (28). -/
structure Conds (k : Nat) (s : State) : Prop where
  le3 : k = 3 → IsaWitness.Forms.Impl.Forms.Conditional.holds 13#4 s.regs.PSTATE = true
  eq5 : k = 5 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false
  ne7 : k = 7 → IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 s.regs.PSTATE = true
  ne21 : k = 21 → IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 s.regs.PSTATE = false
  eq27 : k = 27 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false
  eq28 : k = 28 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false

/-- **The free path's trace invariant** at step `k` from the call entry `s0` (as `DecRef.Inv`,
over the two v2 code images, with the branch flags). -/
structure Inv (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop where
  gpr : s.regs.gpr = e.gAt k
  sp : s.regs.SP_EL0 = e.spAt k
  sys : Agree sysLocs (seeReset s0).regs (seeReset s).regs
  /-- The trajectory view, on untagged addresses (D2473). -/
  view : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.viewAt k q
  codeFo : Step.CodeImg (seeReset s) (e.b + foEntry) foLen foImg
  codeMf : Step.CodeImg (seeReset s) (e.b + mfEntry) mfLen mfImg
  rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2,
    (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  cfg : ∀ q, cfgAt (seeReset s) q = cfgAt (seeReset s0) q
  fgt : Step.FgtTpidrOff (seeReset s).regs
  tls : ArmFull.Register.TPIDR_EL0.get (seeReset s).regs = e.tls
  conds : Conds k s
  /-- The memory frame since the entry (D2473): every low byte that is no tagged twin of a
  store byte reads as at the entry. -/
  fr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
    el0ReadByte? (seeReset s) q = el0ReadByte? (seeReset s0) q

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
