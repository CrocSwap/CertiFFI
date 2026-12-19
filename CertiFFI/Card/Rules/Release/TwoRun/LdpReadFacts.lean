/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFactsDef
public import CertiFFI.Card.Rules.Release.TwoRun.LdpHcallReady
public import CertiFFI.Card.Rules.Release.TwoRun.DataBackedFrame
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CoreFrame

/-!
# `Release.TwoRun.LdpReadFacts`: frames of `LdpReadFacts` and the `LDP` rule's `hcall` from it

`LdpReadFacts pubMem x` is kept by an unchanged-registers-and-memory change (`choiceOcc`, tags,
events), any `SEE` write, an `X[d]` write with `d ≠ Rn` (the pair's VA is unchanged), and a
walk's leaf access-flag update (read access); the register-only changes and the leaf update need
`bigEndPre` (EL0 AArch64 little-endian data) for `DataMemoryBacked`. `ldpReadFacts_hcall` is
`ldp_hcall_of_ready` from the record.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Std.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
open IsaWitness.Release.TwoRun.LdpScope CertiFFI.Card.Rules.Release.TwoRun.DataBackedFrame
open CertiFFI.Card.Rules.Release.TwoRun.LdpHcallReady
open IsaWitness.Forms.Impl.Forms IsaWitness.Std.LdstKit.BigEnd
set_option autoImplicit false

variable {pubMem : Nat → Prop} {x : LoadStore.LdpOffset.Fields}

/-- `bigEndPre` at an EL0 AArch64 user context. -/
theorem bigEndPre_of_userCtx {s : State} (h : Debug.UserCtx s) : bigEndPre s.regs :=
  ⟨h.el0, h.aarch64, h.noAArch32Above, h.aa64el0⟩

/-- The facts move along a `ViewKeep` change with the same registers, given the scope and
backing at the new state. -/
theorem of_view {s t : State} (hr : t.regs = s.regs) (hv : ViewKeep s t)
    (hS : LdpScope pubMem (ldpVA x s.regs) t) (hb : DataMemoryBacked t)
    (h : LdpReadFacts pubMem x s) : LdpReadFacts pubMem x t := by
  obtain ⟨-, -, sep, hl, hlow, hrd, hn⟩ := h
  refine ⟨by rw [hr]; exact hS, hb, hv.sep sep, by rw [hr]; exact hl, by rw [hr]; exact hlow,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [hr, hv.readByte]; exact hrd i hi
  · rw [hr]; exact hv.leaf _ (hn i hi)

/-- Unchanged registers and memory. -/
theorem ldpReadFacts_regs_mem [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (hp : bigEndPre s.regs) (h : LdpReadFacts pubMem x s) : LdpReadFacts pubMem x t :=
  of_view hr (viewKeep_sameRegs hr hm) (ldpScope_regs_mem hr hm h.1)
    (dataMemoryBacked_sameRegs hr hm hp h.2.1) h

/-- `choiceOcc` changes. -/
theorem ldpReadFacts_occ [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    (hp : ∀ s, LdpReadFacts pubMem x s → bigEndPre s.regs) :
    SInvOccIndep (LdpReadFacts pubMem x) :=
  fun s _ h => ldpReadFacts_regs_mem (s := s) rfl rfl (hp s h) h

/-- A `SEE` write. -/
theorem ldpReadFacts_seeSet {s : State} (v : Int) (h : LdpReadFacts pubMem x s) :
    LdpReadFacts pubMem x { s with regs := Register.SEE.set v s.regs } := by
  have hva : ldpVA x (Register.SEE.set v s.regs) = ldpVA x s.regs := rfl
  have hv := viewKeep_seeSet s v
  obtain ⟨hS, hb, sep, hl, hlow, hrd, hn⟩ := h
  refine ⟨?_, dataMemoryBacked_seeSet v hb, hv.sep sep, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hva]; exact ldpScope_see v hS
  · rw [IsaWitness.Release.TwoRun.featureAt_seeSet]; exact hl
  · rw [hva]; exact hlow
  · rw [hva, hv.readByte]; exact hrd i hi
  · rw [hva]; exact hv.leaf _ (hn i hi)

/-- The pair's VA is unchanged by an `X[d]` write to another register than the base. -/
theorem ldpVA_writeX64 (d : BitVec 5) (v : BitVec 64) (r : Regs) (hd : d ≠ x.Rn) :
    ldpVA x (AddSubShift.writeX64 d v r) = ldpVA x r := by
  have hdn : d.toNat ≠ x.Rn.toNat := fun e => hd (BitVec.eq_of_toNat_eq e)
  show AddSubShift.rd64 x.Rn _ + _ = AddSubShift.rd64 x.Rn r + _
  congr 1
  unfold AddSubShift.rd64 AddSubShift.writeX64
  split
  · rfl
  · split
    · rfl
    · simp only [Vector.getElem?_setIfInBounds_ne hdn]

/-- An `X[d]` write to another register than the base. -/
theorem ldpReadFacts_writeX64 [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    {s : State} (d : BitVec 5) (v : BitVec 64) (hd : d ≠ x.Rn)
    (hp : bigEndPre s.regs) (h : LdpReadFacts pubMem x s) :
    LdpReadFacts pubMem x { s with regs := AddSubShift.writeX64 d v s.regs } := by
  have hva := ldpVA_writeX64 (x := x) d v s.regs hd
  have hv := viewKeep_writeX64 s d v
  obtain ⟨hS, hb, sep, hl, hlow, hrd, hn⟩ := h
  refine ⟨?_, dataMemoryBacked_writeX64 s d v hp hb, hv.sep sep, ?_, ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  · show LdpScope pubMem (ldpVA x (AddSubShift.writeX64 d v s.regs)) _
    rw [hva]; exact ldpScope_writeX64 d v hS
  · rw [IsaWitness.Release.TwoRun.featureAt_writeX64]; exact hl
  · show (ldpVA x (AddSubShift.writeX64 d v s.regs)).toNat + 16 ≤ 2 ^ 55
    rw [hva]; exact hlow
  · show (el0ReadByte? _ (ldpVA x (AddSubShift.writeX64 d v s.regs) + _)).isSome
    rw [hva, hv.readByte]; exact hrd i hi
  · show IsaWitness.Release.Export.ReadReadyView.NormalLeaf _
      (ldpVA x (AddSubShift.writeX64 d v s.regs) + _)
    rw [hva]; exact hv.leaf _ (hn i hi)

/-- A walk's leaf access-flag update of a read access. -/
theorem ldpReadFacts_leafUpdate [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {s : State} {va : BitVec 64} {c : Cfg} {acc : Access} {alt : Alt}
    (hc : cfgAt s va = some c) (hw : acc.write = false)
    (halt : alt ∈ (translate c (memOf s) acc va).alts) (hp : bigEndPre s.regs)
    (h : LdpReadFacts pubMem x s) :
    LdpReadFacts pubMem x { s with mem := applyUpdate c.ee s.mem alt.update } :=
  of_view (s := s) rfl (viewKeep_leafUpdate hc halt h.2.2.1) (ldpScope_applyUpdate hc hw halt h.1)
    (dataMemoryBacked_leafUpdate hc halt hp h.2.1) h

/-- The `LDP` rule's `hcall` from the record. -/
theorem ldpReadFacts_hcall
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
    {s : State} (h : LdpReadFacts pubMem x s) :
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set seeI s.regs →
      st.mem = s.mem →
      ∃ v t, (Call.mem (IsaWitness.Std.Mem.Call.readP (ldpVA x s.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (ldpAcc D (Register.SEE.set seeI s.regs)) true)).run st = .ok v t :=
  ldp_hcall_of_ready x s h.1 h.2.1 h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 h.2.2.2.2.1

end CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
