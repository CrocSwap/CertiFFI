module
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrame
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.MemArgs
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.ModelIface.Step.Interface.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.PrefixGuarded
public import CertiFFI.Card.Rules.Release.Export.BranchOk
@[expose] public section
open CertiFFI.Card.Execution.Memory.Translation
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open CertiFFI.Card.Rules.Release.Export.ReadReadyView
open CertiFFI.Card.Rules.Release.Export.ReadReadyView.AccScope
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- **A/D.** At the SEE-set executing state: data memory backed, the memory premises, the
read-state invariant, EL0 data little-endian (`bigEnd = false`, from `DataMemoryBacked`'s
`littleEndian` through the model's `BigEndian`), and FEAT_LSE2 (`MemPremises.lse2`). -/
theorem site_mem [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    {canon inv : InventoryWitnesses} {s sF s0 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} (see : Int)
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w) :
    DataMemoryBacked { s0 with regs := Register.SEE.set see s0.regs } ∧
      Mem.Store.MemPremises { s0 with regs := Register.SEE.set see s0.regs } ∧
      ExecInvW [] { s0 with regs := Register.SEE.set see s0.regs }
        { s0 with regs := Register.SEE.set see s0.regs } ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set see s0.regs) = false ∧
      featureAt s0.regs .FEAT_LSE2 = true := by
  obtain ⟨phase, back, mem, ei⟩ :=
    IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) reach H.memCfg
  have phaseU := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready (s := s0) see phase
  obtain ⟨bu, mu, eu⟩ := IsaWitness.Std.SveV1.sveWalkFrame (see := see)
    (u := { s0 with regs := Register.SEE.set see s0.regs }) back mem ei rfl rfl phaseU
  refine ⟨bu, mu, eu, ?_, mem.lse2⟩
  have uc := phaseU.1.user
  have run :=
    IsaWitness.ModelIface.Arch.ArchFacts.LoadStore.Pair.Facts.bigEndian_run (hMF := inferInstance)
    { s0 with regs := Register.SEE.set see s0.regs } uc.el0 uc.aarch64 uc.noAArch32Above uc.aa64el0
  have le := bu.littleEndian .AccessType_GPR
  simp only [runVal, run, Option.some.injEq] at le
  exact le
open CertiFFI.Card.Rules.Release.Export.ReadReadyView in
/-- **B/C.** The LDP's `ReadReady` at the case-program start state `st` (SEE set at the executing
state, same memory), from the EL0 view at the cycle start: the 16 bytes readable, read/descriptor
separation (D-READDESCDISJ), Normal leaves at the read (D-NORMALLEAF) and no wrap below bit 55. -/
theorem ldp_readReady [IsaWitness.ModelIface.ModelFacts.ForArch]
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
    {va : BitVec 64} (hb : ∀ i < 16, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome)
    (hn : ∀ i < 16, NormalLeaf st (va + BitVec.ofNat 64 i)) (hlow : va.toNat + 16 ≤ 2 ^ 55)
    (D : AccessDescriptor) :
    IsaWitness.Std.Leak.ReadReady st va
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
        (Register.SEE.set see s0.regs)) 16 true := by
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
  have hbU : ∀ i < 16, (el0ReadByte? U (va + BitVec.ofNat 64 i)).isSome := fun i hi => by
    rw [rdU, rd]; exact hb i hi
  have hnU : ∀ i < 16, NormalLeaf U (va + BitVec.ofNat 64 i) := fun i hi c' hc' => by
    rw [← cst] at hc'
    have := hn i hi c' hc'
    rwa [mo] at this
  have hNonSec : IsaWitness.Std.UserView.NonSecureCycle U.regs := eu.1.1.1.2
  have hTme : featureAt U.regs .FEAT_TME = false := eu.1.1.2.1.1.2.1
  have hss : Mem.security0 U.regs = SecurityState.SS_NonSecure := by
    have h1 := hNonSec.1
    have h2 := hNonSec.2.1
    have h3 := hNonSec.2.2
    unfold Mem.security0
    rw [h1, h2, h3]
    rfl
  have htme : Mem.tmeFlag U.regs = false := by simp [Mem.tmeFlag, hTme]
  have A := dataLoadAcc_accGPR0 D U.regs
  have S := accScope_accGPR0 D U.regs hss htme
  have M :
      MachineScope U (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D U.regs) := by
    obtain ⟨c1, sc⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu va _
      S.el0 S.nonsecure S.kind S.plain
    refine ⟨?_, sc.execEL0, sc.aarch64, sc.aa64el0, sc.noA32, sc.curSS, sc.noSPE, sc.debugQuiet⟩
    intro x c' hc'
    obtain ⟨c2, sc2⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu x _
      S.el0 S.nonsecure S.kind S.plain
    rw [sc2.cfg] at hc'
    cases hc'
    exact sc2.s1on
  have R := readReady_of_view U va _ 16 true bu mu disU A S M hbU
    (fun _ i hi => unalignedReadOk_of_normal (hbU i hi) (hnU i hi)) (by decide) (by decide)
    (by intro h; simp [Mem.accGPR0, Mem.accGPR] at h) hlow
  exact readReady_congr hrU hmU R

/-- **E.** No branch-target fault at the SEE-set executing state when the cycle starts with
`PSTATE.BTYPE = 0` or on a page that is not guarded (the fetch keeps `PSTATE` and records the
page's guarded bit; the decoder's `SEE` write is not read). -/
theorem site_bti [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} (see : Int)
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (hbt : Walk.BranchOk s) :
    btiFault { s0 with regs := Register.SEE.set see s0.regs } = false := by
  change btiFault s0 = false
  unfold btiFault
  rcases hbt with h | h
  · have zero : s0.regs.PSTATE.BTYPE = 0#2 := by rw [(reach_regs hS4 H reach).2.2]; exact h
    rw [zero]; simp
  · have page := PrefixGuarded.prefixGuarded hS4 (reachFetchHyp H) reach
    have open_ : Register.InGuardedPage.get s0.regs = false :=
      page.trans (by simp [IsaWitness.Std.UserView.fetchGuarded, h])
    rw [open_]; simp

end CertiFFI.Card.Rules.Release.Export.SvebM1b
