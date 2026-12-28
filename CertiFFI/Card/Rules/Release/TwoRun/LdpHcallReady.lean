/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunLdpHcallReady
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.Internal.SeeScope
public import IsaWitness.Release.Export.TwoRunLdpReadOk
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

open IsaWitness.Release.TwoRun.LdpHcallReady (dataMemoryBacked_seeSet inScope_of_ldpScope machineScope_of_inScope)
@[expose] public noncomputable section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.TwoRun.LdpScope (LdpScope ldpScope_see)
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpHcallReady
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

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
    (s : State) (hS : LdpScope pubMem (IsaWitness.Release.TwoRun.LdpReadOk.ldpVA x s.regs) s) (hb : DataMemoryBacked s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hrd : ∀ i < 16, (el0ReadByte? s (IsaWitness.Release.TwoRun.LdpReadOk.ldpVA x s.regs + BitVec.ofNat 64 i)).isSome)
    (hn : ∀ i < 16, NormalLeaf s (IsaWitness.Release.TwoRun.LdpReadOk.ldpVA x s.regs + BitVec.ofNat 64 i))
    (hlow : (IsaWitness.Release.TwoRun.LdpReadOk.ldpVA x s.regs).toNat + 16 ≤ 2 ^ 55) :
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set IsaWitness.Release.TwoRun.LdpReadOk.seeI s.regs →
      st.mem = s.mem →
      ∃ v t, (Call.mem (IsaWitness.Std.Mem.Call.readP (IsaWitness.Release.TwoRun.LdpReadOk.ldpVA x s.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Release.TwoRun.LdpReadOk.ldpAcc D (Register.SEE.set IsaWitness.Release.TwoRun.LdpReadOk.seeI s.regs)) true)).run st =
        .ok v t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have V := ViewKeep.viewKeep_seeSet s IsaWitness.Release.TwoRun.LdpReadOk.seeI
  have hS' : LdpScope pubMem (IsaWitness.Release.TwoRun.LdpReadOk.ldpVA x s.regs) (IsaWitness.Release.TwoRun.LdpReadOk.postSee s) := ldpScope_see _ hS
  have hacc' : AccRegsOk (IsaWitness.Release.TwoRun.LdpReadOk.postSee s).regs := hS'.2.1
  refine IsaWitness.Release.TwoRun.LdpReadOk.ldp_hcall_of_view x s (dataMemoryBacked_seeSet _ hb) hS'.1.memPrem (V.sep sep)
    (fun D => by
      obtain ⟨c, hI⟩ := inScope_of_ldpScope hS' D
      exact machineScope_of_inScope hI hS'.1.el20 rfl rfl) hacc'.1 hacc'.2
    (fun i hi => by rw [V.readByte]; exact hrd i hi)
    (fun i hi => IsaWitness.Release.Export.ReadReadyView.unalignedReadOk_of_normal
      (by rw [V.readByte]; exact hrd i hi) (V.leaf _ (hn i hi))) hlow

end CertiFFI.Card.Rules.Release.TwoRun.LdpHcallReady
