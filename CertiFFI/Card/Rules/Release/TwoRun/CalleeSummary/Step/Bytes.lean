/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.StView
/-!
# `Release.TwoRun.CalleeSummary.Step.Bytes`: the EL0 byte view across one step (D2309)

Stated at the cycle start `s` (no internal state is left to the caller), with the end state's
configuration kept (`CycleHop.cycle_hops`). `bytes_of_reach`: a step whose end memory is the
executing state's (ALU, branch, `mrs`; the kit lemmas give `t.mem = sExec.mem` and the reach)
keeps every EL0 byte. `bytes_of_store`: a planned store (`PlannedWritePost` at the call state
`st`, as the kit `_mem` lemmas give it) keeps every low byte outside the footprint and reads the
stored data inside it, from `ReadDescDisjoint s` and `WriteNoAlias s` (`st_view`).
-/
open IsaWitness.Release.Export.KitMem (PlannedWritePost)
open IsaWitness.Release.Export.KitMem (InFoot WriteNoAlias)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate CertiFFI.Card.Rules.Release.Export.KitMem IsaWitness.Release.Export
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]

/-- **A step ending on the executing state's memory keeps every EL0 byte.** -/
theorem bytes_of_reach (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 t : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hmem : t.mem = s0.mem) (hcfg : ∀ x, cfgAt t x = cfgAt s x) (x : BitVec 64) :
    el0ReadByte? t x = el0ReadByte? s x := by
  obtain ⟨-, cfg, -⟩ :=
    IsaWitness.Std.SveV1.fetchTaken hCL hS4 (IsaWitness.Release.Export.SvebM1b.reachFetchHyp H) reach
  exact (IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
    (fun q => (hcfg q).trans (cfg q).symm) hmem x).trans
    (IsaWitness.Release.Export.SvebM1b.reach_el0ReadByte hCL hS4 H reach sep x)

/-- **A planned store's byte view, stated at the cycle start.** -/
theorem bytes_of_store (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 st t1 t : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hr : st.regs = Register.SEE.set see s0.regs) (hm : st.mem = s0.mem)
    {va : BitVec 64} {n : Nat} {data : BitVec (n * 8)}
    (hP : PlannedWritePost st va n data t1) (hna : WriteNoAlias s va n)
    (hmem : t.mem = t1.mem) (hcfg : ∀ x, cfgAt t x = cfgAt s x) :
    (∀ x : BitVec 64, x.getLsbD 55 = false → ¬ InFoot va n x →
      el0ReadByte? t x = el0ReadByte? s x) ∧
    ∀ j < n, el0ReadByte? t (va + BitVec.ofNat 64 j) = some (data.extractLsb' (8 * j) 8) := by
  obtain ⟨call, rd, dis, wna, -⟩ := st_view hCL hS4 H reach sep hr hm
  have c1 : ∀ q, cfgAt t1 q = cfgAt st q := fun q =>
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only st t1 q hP.1
  have tt : ∀ q, el0ReadByte? t q = el0ReadByte? t1 q := fun q =>
    IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
      (fun q => (hcfg q).trans ((call q).symm.trans (c1 q).symm)) hmem q
  obtain ⟨fr, rb⟩ := hP.2 dis (wna va n hna)
  exact ⟨fun x hx hf => (tt x).trans ((fr x hx hf).trans (rd x)),
    fun j hj => (tt _).trans (rb j hj)⟩

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
