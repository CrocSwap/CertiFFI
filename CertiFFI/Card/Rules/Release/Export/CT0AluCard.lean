/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CT0AluCardDefs
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.AluWord
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
public import CertiFFI.Card.Rules.Release.TwoRun.CardFrameSame
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubOK
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.RetOff

/-! ALU-word decode pairing and closure under register and SEE writes. -/

@[expose] public section
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
open CertiFFI.Card.Rules.Release.TwoRun.ViewKeep.ViewKeep
namespace CertiFFI.Card.Rules.Release.Export.CT0AluCard
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)
set_option autoImplicit false

/-! ## Views kept by a single-run update -/

/-- From the internal record (the RET word's frame gives one). -/
theorem ViewKeep.ofInt {s t : State} (h : TwoRun.ViewKeep.ViewKeep s t) : ViewKeep s t :=
  ⟨h.cfg, h.readPA, h.readByte, h.code, h.leaf, h.fetch, h.sep⟩

/-- To the internal record. -/
theorem ViewKeep.toInt {s t : State} (h : ViewKeep s t) : TwoRun.ViewKeep.ViewKeep s t :=
  ⟨h.cfg, h.readPA, h.readByte, h.code, h.leaf, h.fetch, h.sep⟩

/-- The copy and the internal record are equivalent, field by field (reviewer-2: no drift). -/
theorem viewKeep_iff {s t : State} : ViewKeep s t ↔ TwoRun.ViewKeep.ViewKeep s t :=
  ⟨ViewKeep.toInt, ViewKeep.ofInt⟩

/-- Registers and memory unchanged. -/
theorem viewKeep_sameRegs {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem) :
    ViewKeep s t :=
  ViewKeep.ofInt (TwoRun.ViewKeep.viewKeep_sameRegs hr hm)

/-- A `SEE` write. -/
theorem viewKeep_seeSet (s : State) (v : Int) :
    ViewKeep s { s with regs := Register.SEE.set v s.regs } :=
  ViewKeep.ofInt (TwoRun.ViewKeep.viewKeep_seeSet s v)

/-- An `X[d]` write. -/
theorem viewKeep_writeX64 (s : State) (d : BitVec 5) (x : BitVec 64) :
    ViewKeep s { s with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs } :=
  ViewKeep.ofInt (TwoRun.ViewKeep.viewKeep_writeX64 s d x)

/-- The physical memory view depends only on `mem`. -/
theorem memOf_congr {s t : State} (hm : t.mem = s.mem) : Translate.memOf t = Translate.memOf s := by
  unfold Translate.memOf; rw [hm]

/-! ## Single-run frames -/

theorem userCtx_seeSet : type_of% @IsaWitness.Release.TwoRun.userCtx_seeSet := @IsaWitness.Release.TwoRun.userCtx_seeSet
theorem userCtx_writeX64 : type_of% @IsaWitness.Release.TwoRun.userCtx_writeX64 := @IsaWitness.Release.TwoRun.userCtx_writeX64
theorem writeX64_eq : type_of% @IsaWitness.Release.TwoRun.writeX64_eq := @IsaWitness.Release.TwoRun.writeX64_eq
theorem implParams_seeSet : type_of% @IsaWitness.Release.TwoRun.implParams_seeSet := @IsaWitness.Release.TwoRun.implParams_seeSet
theorem implParams_writeX64 : type_of% @IsaWitness.Release.TwoRun.implParams_writeX64 := @IsaWitness.Release.TwoRun.implParams_writeX64
theorem census_seeSet : type_of% @IsaWitness.Release.TwoRun.census_seeSet := @IsaWitness.Release.TwoRun.census_seeSet
theorem census_writeX64 : type_of% @IsaWitness.Release.TwoRun.census_writeX64 := @IsaWitness.Release.TwoRun.census_writeX64

/-! ## Structural label lemmas -/

theorem slab_le_refl : type_of% @SLab.Le.refl := @SLab.Le.refl

/-! ## E-alu -/

/-- The internal record. -/
theorem AluStepInv.toInt {I : State → Prop} {d : BitVec 5} (h : AluStepInv I d) :
    IsaWitness.Release.TwoRun.AluWord.AluStepInv I d :=
  ⟨h.occ, h.see, h.wx, h.user, h.off, h.btype, h.impl, h.census⟩

/-- From the internal record. -/
theorem AluStepInv.ofInt {I : State → Prop} {d : BitVec 5} (h : IsaWitness.Release.TwoRun.AluWord.AluStepInv I d) :
    AluStepInv I d :=
  ⟨h.occ, h.see, h.wx, h.user, h.off, h.btype, h.impl, h.census⟩

/-- The copy and the internal record are equivalent, field by field (reviewer-2: no drift). -/
theorem aluStepInv_iff {I : State → Prop} {d : BitVec 5} :
    AluStepInv I d ↔ IsaWitness.Release.TwoRun.AluWord.AluStepInv I d :=
  ⟨AluStepInv.toInt, AluStepInv.ofInt⟩

variable {real : Type} [SailReal real] [SailReal.Laws real]
variable {pub : List Loc} {pubMem : Nat → Prop} {R : State → Prop} {I : State → Prop}

/-- `ADD` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_add (x : Impl.Forms.AddSubShift.Fields)
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Add.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Add.data.encode x)) :=
  IsaWitness.Release.TwoRun.AluWord.aluWord_add x hx hf hpc hI.toInt hR

/-- `SUB` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_sub (x : Impl.Forms.AddSubShift.Fields)
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Sub.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Sub.data.encode x)) :=
  IsaWitness.Release.TwoRun.AluWord.aluWord_sub x hx hf hpc hI.toInt hR

/-- `AND` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_and (x : Impl.Forms.LogicalShift.And.Fields)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.And.operands x) =
      false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.And.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.And.data.encode x)) :=
  IsaWitness.Release.TwoRun.AluWord.aluWord_and x hx hf hpc hI.toInt hR

/-- `BIC` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_bic (x : Impl.Forms.LogicalShift.Bic.Fields)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Bic.operands x) =
      false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Bic.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Bic.data.encode x)) :=
  IsaWitness.Release.TwoRun.AluWord.aluWord_bic x hx hf hpc hI.toInt hR

/-- `ORN` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_orn (x : Impl.Forms.LogicalShift.Orn.Fields)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orn.operands x) =
      false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orn.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orn.data.encode x)) :=
  IsaWitness.Release.TwoRun.AluWord.aluWord_orn x hx hf hpc hI.toInt hR

/-- `ORR` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_orr (x : Impl.Forms.LogicalShift.Orr.Fields)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orr.operands x) =
      false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orr.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orr.data.encode x)) :=
  IsaWitness.Release.TwoRun.AluWord.aluWord_orr x hx hf hpc hI.toInt hR

/-- `UBFM` word: the decode pairing from the closure record and `SEE = -1`. -/
theorem aluWord_ubfm (x : Impl.Forms.MaskImmediate.Fields)
    (hw : Impl.Forms.Bitfield.wrongFields x = false)
    (hm : (Impl.Forms.Bitfield.masks x).isSome = true)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Bitfield.Ubfm.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Bitfield.Ubfm.data.encode x)) :=
  IsaWitness.Release.TwoRun.AluWord.aluWord_ubfm x hw hm hf hpc hI.toInt hR

/-! ## E-pub (D2190) -/

private theorem nongpr_reads :
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.endReads, ∀ i, l ≠ Loc.gpr i) ∧
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.ssReads, ∀ i, l ≠ Loc.gpr i) := by
  decide

/-- Every filter that keeps the non-register locations of `cyclePubP ++ [InGuardedPage]` gives a
public set meeting `CyclePubOK`. -/
theorem cyclePubOK_filterP (pf : Loc → Bool)
    (hpf : ∀ l, (∀ i, l ≠ Loc.gpr i) → pf l = true) :
    IsaWitness.Release.TwoRun.CyclePubOK ((IsaWitness.Release.TwoRun.cyclePubP ++ [Loc.bBool .InGuardedPage]).filter pf) := by
  have E : IsaWitness.Release.TwoRun.CyclePubOK IsaWitness.Release.TwoRun.cyclePubP := by
    obtain ⟨hno, hfpA, hamb, hcond, hrest, hvl, hfpE, hreads, hen, hss, -⟩ :=
      IsaWitness.Release.TwoRun.cyclePubP_joint
    exact ⟨hno, hfpA, hamb, hcond, hrest, hvl, hfpE, by decide, hreads, hen, hss⟩
  have src : ∀ {l}, l ∈ (IsaWitness.Release.TwoRun.cyclePubP ++ [Loc.bBool .InGuardedPage]).filter pf →
      l ∈ IsaWitness.Release.TwoRun.cyclePubP ∨ l = Loc.bBool .InGuardedPage := by
    intro l hl
    rcases List.mem_append.mp (List.mem_filter.mp hl).1 with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)
  have kp : ∀ {l}, l ∈ IsaWitness.Release.TwoRun.cyclePubP → (∀ i, l ≠ .gpr i) →
      l ∈ (IsaWitness.Release.TwoRun.cyclePubP ++ [Loc.bBool .InGuardedPage]).filter pf := fun hl hn =>
    List.mem_filter.mpr ⟨List.mem_append_left _ hl, hpf _ hn⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; rcases src hl with h | rfl
    · exact E.no l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.fpA l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.amb l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.cond l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.rest l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.vlow l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.fpE l h
    · decide
  · exact kp E.pc (by intro i h; cases h)
  · intro l hl; exact kp (E.reads l hl) (nongpr_reads.1 l hl)
  · intro l hl; exact kp (E.en l hl) (nongpr_reads.2 l hl)
  · exact kp E.ss (by intro i h; cases h)

end CertiFFI.Card.Rules.Release.Export.CT0AluCard
