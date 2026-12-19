/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.ReadReadyViewTc
/-!
# `Release.TwoRun.CalleeSummary.Step.ReadReadyN`: a single load's read is ready, any size (D2309)

`ldr_readReadyN`: `ReadReadyViewTc.ldr_readReadyT` (8 bytes) for any natural load size
`n ∈ {1, 2, 4, 8, 16}`, by the same proof; the push fast path's `ldr w8, [x0]` reads 4 bytes.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Forms.Impl
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.ReadReadyViewTc
set_option autoImplicit false

open IsaWitness.Release.Export.ReadReadyView CertiFFI.Card.Rules.Release.Export.ReadReadyView in
/-- `IscLoadArms.ldr_readReady` with the access descriptor's tag-check flag `tc` free (`false`
for an `SP` base), the same proof: the
`ReadReady` at the case-program start state `st` (SEE set at the executing
state, same memory), from the EL0 view at the cycle start: the 8 bytes readable, read/descriptor
separation (D-READDESCDISJ), Normal leaves at the read (D-NORMALLEAF) and no wrap below bit 55. -/
theorem ldr_readReadyN [IsaWitness.ModelIface.ModelFacts.ForArch]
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
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 st : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hr : st.regs = Register.SEE.set see s0.regs) (hm : st.mem = s0.mem)
    {va : BitVec 64} {n : Nat}
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hb : ∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome)
    (hn : ∀ i < n, NormalLeaf st (va + BitVec.ofNat 64 i)) (hlow : va.toNat + n ≤ 2 ^ 55)
    (tc : Bool) (D : AccessDescriptor) :
    IsaWitness.Std.Leak.ReadReady st va
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D
        (Register.SEE.set see s0.regs)) n false := by
  let U : State := { s0 with regs := Register.SEE.set see s0.regs }
  have hrU : st.regs = U.regs := hr
  have hmU : st.mem = U.mem := hm
  obtain ⟨bu, mu, eu, -, -⟩ := site_mem see H reach
  obtain ⟨rd, dis, -⟩ := site_view hCL hS4 H reach sep hr hm
  have cst : ∀ x, cfgAt st x = cfgAt U x := fun x =>
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only U st x hrU
  have mo : memOf st = memOf U := by unfold memOf; rw [hmU]
  have rdU : ∀ x, el0ReadByte? U x = el0ReadByte? st x := fun x =>
    (IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg cst hmU x).symm
  have disU : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint U :=
    (CertiFFI.Card.Execution.Memory.Translation.read_frame (fun x => (cst x).symm) hmU.symm).1 dis
  have hbU : ∀ i < n, (el0ReadByte? U (va + BitVec.ofNat 64 i)).isSome := fun i hi => by
    rw [rdU, rd]; exact hb i hi
  have hnU : ∀ i < n, NormalLeaf U (va + BitVec.ofNat 64 i) := fun i hi c' hc' => by
    rw [← cst] at hc'
    have := hn i hi c' hc'
    rwa [mo] at this
  have hNonSec : IsaWitness.Std.UserView.NonSecureCycle U.regs := eu.1.1.1.2
  have hTme : featureAt U.regs .FEAT_TME = false := eu.1.1.2.1.1.2.1
  have hss : IsaWitness.Std.Mem.security0 U.regs = SecurityState.SS_NonSecure := by
    have h1 := hNonSec.1
    have h2 := hNonSec.2.1
    have h3 := hNonSec.2.2
    unfold IsaWitness.Std.Mem.security0
    rw [h1, h2, h3]
    rfl
  have htme : IsaWitness.Std.Mem.tmeFlag U.regs = false := by
    simp [IsaWitness.Std.Mem.tmeFlag, hTme]
  have A := dataLoadAcc_accGPR0T tc D U.regs
  have S := accScope_accGPR0T tc D U.regs hss htme
  have M :
      MachineScope U (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D U.regs) := by
    obtain ⟨c1, sc⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu va _
      S.el0 S.nonsecure S.kind S.plain
    refine ⟨?_, sc.execEL0, sc.aarch64, sc.aa64el0, sc.noA32, sc.curSS, sc.noSPE, sc.debugQuiet⟩
    intro x c' hc'
    obtain ⟨c2, sc2⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu x _
      S.el0 S.nonsecure S.kind S.plain
    rw [sc2.cfg] at hc'
    cases hc'
    exact sc2.s1on
  have R := readReady_of_view U va _ n false bu mu disU A S M hbU
    (fun _ i hi => unalignedReadOk_of_normal (hbU i hi) (hnU i hi)) size
    (fun h => absurd h (by decide))
    (by intro h; cases tc <;> simp [IsaWitness.Std.Mem.accGPR0, IsaWitness.Std.Mem.accGPR] at h)
    hlow
  exact readReady_congr hrU hmU R

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step
