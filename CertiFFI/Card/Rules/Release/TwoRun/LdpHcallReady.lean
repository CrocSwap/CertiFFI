/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.Internal.SeeScope
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
public import IsaWitness.Release.Export.TwoRunCycleLdpR

/-!
# `Release.TwoRun.LdpHcallReady`: the `LDP` rule's `hcall` from the word's own state (D2122 E3)

`ldp_hcall_of_ready`: `LdpWord.ldpWord_spair`'s `hcall` from facts at the `LDP` word's start state
`s` (before the decode's `SEE` write) that a card invariant carries and frames, all stable under
draw occurrences: the pair's `LdpScope` (load readiness, access registers, in-scope halves),
data-memory backing, read/descriptor separation, and the 16 bytes EL0-readable on normal leaves,
below `2 ^ 55`. The `SEE` write is crossed here (`ldpScope_see`, `dataMemoryBacked_seeSet`,
`ViewKeep.viewKeep_seeSet`), the load's machine scope comes from the scope's in-scope access and
the EL2&0 regime (`machineScope_of_inScope`), unaligned readability from the normal leaves
(`ReadReadyView.unalignedReadOk_of_normal`), then `LdpReadOk.ldp_hcall_of_view`.
Not a CT0 claim.
-/

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.TwoRun.LdpScope (LdpScope ldpScope_see)
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpHcallReady
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- `DataMemoryBacked` survives a `SEE` write: `cfgAt` and memory are kept, and the endianness
answer does not read `SEE`. -/
theorem dataMemoryBacked_seeSet {s : State} (v : Int) (h : DataMemoryBacked s) :
    DataMemoryBacked { s with regs := Register.SEE.set v s.regs } := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hc := cfgAt_seeSet s v
  have hmo : memOf { s with regs := Register.SEE.set v s.regs } = memOf s := rfl
  refine ⟨fun va => by rw [hc]; exact h.cfg va, fun va c hcv a hf d hd i hi => ?_,
    fun va c hcv a hf alt halt pa at' nG gp ho => ?_,
    fun va c hcv a hf hw alt halt pa at' nG gp ho va' c' hc' a' d hd => ?_, fun k => ?_⟩
  · rw [hc] at hcv; rw [hmo] at hd
    exact h.walkBacked va c hcv a hf d hd i hi
  · rw [hc] at hcv; rw [hmo] at halt
    exact h.pageBacked va c hcv a hf alt halt pa at' nG gp ho
  · rw [hc] at hcv hc'; rw [hmo] at halt hd
    exact h.tablesProtected va c hcv a hf hw alt halt pa at' nG gp ho va' c' hc' a' d hd
  · exact (IsaWitness.Std.UserView.SeeScope.bigEndian_See s v k).trans (h.littleEndian k)

/-- `MachineScope` for any descriptor with an in-scope access's type and security state, when
every configuration is in EL2&0 (`LoadReady.el20`): stage 1 is on for the in-scope access's
regime, which is every configuration's. -/
theorem machineScope_of_inScope {s : State} {va : BitVec 64} {acc acc' : AccessDescriptor}
    {c : Cfg} (hI : InScope s va acc c)
    (hEL : runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s =
      some .Regime_EL20)
    (hk : acc'.acctype = acc.acctype) (hss : acc'.ss = acc.ss) :
    CertiFFI.Card.Rules.Release.Export.ReadReadyView.MachineScope s acc' := by
  have reg : ∀ {va' : BitVec 64} {c' : Cfg}, cfgAt s va' = some c' → c'.regime = .Regime_EL20 :=
    fun hc' => by
      obtain ⟨_, hfc⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hc'
      have h1 := hfc.regime
      rw [hEL] at h1
      exact Option.some.inj h1.symm
  refine ⟨fun va' c' hc' => ?_, hI.execEL0, hI.aarch64, hI.aa64el0, hI.noA32,
    by rw [hss]; exact hI.curSS, hI.noSPE, hI.debugQuiet⟩
  rw [hk, reg hc', ← reg hI.cfg]
  exact hI.s1on

/-- An `LdpScope` state has an in-scope EL0 GPR load at `va` for its own registers. -/
theorem inScope_of_ldpScope {pubMem : Nat → Prop} {va : BitVec 64} {s : State}
    (h : LdpScope pubMem va s) (D : AccessDescriptor) :
    ∃ c, InScope s va (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs)
      c := by
  have hp := h.2.2.2 D s.regs h.2.1
  by_cases hq : IsaWitness.Std.Mem.Store.inQuantity16 va 16
  · obtain ⟨c, hI, -⟩ := hp.1 hq
    exact ⟨c, hI⟩
  · obtain ⟨c₁, -, hI, -⟩ := hp.2 hq
    exact ⟨c₁, hI⟩

/-- **`hcall` from the word's own state.** -/
theorem ldp_hcall_of_ready
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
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
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {pubMem : Nat → Prop} (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
    (s : State) (hS : LdpScope pubMem (LdpReadOk.ldpVA x s.regs) s) (hb : DataMemoryBacked s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hrd : ∀ i < 16, (el0ReadByte? s (LdpReadOk.ldpVA x s.regs + BitVec.ofNat 64 i)).isSome)
    (hn : ∀ i < 16, NormalLeaf s (LdpReadOk.ldpVA x s.regs + BitVec.ofNat 64 i))
    (hlow : (LdpReadOk.ldpVA x s.regs).toNat + 16 ≤ 2 ^ 55) :
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set LdpReadOk.seeI s.regs →
      st.mem = s.mem →
      ∃ v t, (Call.mem (IsaWitness.Std.Mem.Call.readP (LdpReadOk.ldpVA x s.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (LdpReadOk.ldpAcc D (Register.SEE.set LdpReadOk.seeI s.regs)) true)).run st =
        .ok v t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have V := ViewKeep.viewKeep_seeSet s LdpReadOk.seeI
  have hS' : LdpScope pubMem (LdpReadOk.ldpVA x s.regs) (LdpReadOk.postSee s) := ldpScope_see _ hS
  have hacc' : AccRegsOk (LdpReadOk.postSee s).regs := hS'.2.1
  refine LdpReadOk.ldp_hcall_of_view x s (dataMemoryBacked_seeSet _ hb) hS'.1.memPrem (V.sep sep)
    (fun D => by
      obtain ⟨c, hI⟩ := inScope_of_ldpScope hS' D
      exact machineScope_of_inScope hI hS'.1.el20 rfl rfl) hacc'.1 hacc'.2
    (fun i hi => by rw [V.readByte]; exact hrd i hi)
    (fun i hi => CertiFFI.Card.Rules.Release.Export.ReadReadyView.unalignedReadOk_of_normal
      (by rw [V.readByte]; exact hrd i hi) (V.leaf _ (hn i hi))) hlow

end CertiFFI.Card.Rules.Release.TwoRun.LdpHcallReady
