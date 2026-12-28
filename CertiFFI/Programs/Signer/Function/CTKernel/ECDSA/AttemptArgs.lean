/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptPointStage
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Set up the scalar arithmetic and preserve the accumulated validity bits. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaAttemptBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

open V (Reads Written writeResult Octets part source)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
variable {sc : BitVec 64}

open V (delta TestedWord)

open V (Effect)
structure Setup (t u : StateSnap) (i j : Nat) : Prop extends Step t u where
  regs : ∀ l : Fin 31, 19 ≤ l.val → l.val < 30 → l.val ≠ i → l.val ≠ j → u.g[l.val] = t.g[l.val]

theorem Setup.effect (h : Setup t u 0 0) : Effect t 0 0 u := by
  refine ⟨⟨h.sp,fun i lo hi => h.regs i lo hi (by omega) (by omega)⟩,?_,?_⟩
  · intro _ _ _ _ _ _; rw [h.mem]
  · intro _ _; rw [h.mem]

private theorem read29 (pc p : BitVec 64) (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs pc g p 0#4) = g[29] := rfl

private theorem sub40 (p : BitVec 64) :
    p + 400#64 - AddSubImm.immOf 40#12 0#1 = p + 360#64 := by
  change p + 400#64 - 40#64 = _
  bv_omega

private theorem sub72 (p : BitVec 64) :
    p + 400#64 - AddSubImm.immOf 72#12 0#1 = p + 328#64 := by
  change p + 400#64 - 72#64 = _
  bv_omega

private theorem sub104 (p : BitVec 64) :
    p + 400#64 - AddSubImm.immOf 104#12 0#1 = p + 296#64 := by
  change p + 400#64 - 104#64 = _
  bv_omega

private theorem sub136 (p : BitVec 64) :
    p + 400#64 - AddSubImm.immOf 136#12 0#1 = p + 264#64 := by
  change p + 400#64 - 136#64 = _
  bv_omega

private theorem sub168 (p : BitVec 64) :
    p + 400#64 - AddSubImm.immOf 168#12 0#1 = p + 232#64 := by
  change p + 400#64 - 168#64 = _
  bv_omega

theorem setup42 (im : Code E base) (h : Frame s v t)
    (stack : ByteBudget E s t.sp 496) (inf : BitVec 64)
    (rd : ReadOK s t.V (t.sp + 96#64) 8 inf) :
    ∃ u, Contract E (pcAt base 42) (pcAt base 46) (atSnap s t) (atSnap s u) ∧
      Setup t u 20 26 ∧
      u.g[0] = u.sp + 264#64 ∧ u.g[20] = t.g[0] ∧ u.g[26] = t.g[21] - inf := by
  have ok : Block9Ok E s base t.g t.sp t.fl t.V inf := by
    constructor <;> try simp [baseOf]
    · exact rd
    · exact stack.align8_at 12
    · intro _; simpa using stack.alignBits 0 (by decide)
  refine ⟨block9_out base t.g t.sp t.fl t.V inf,
    block9 E im.good im.det s base t.g t.sp t.fl t.V inf im.code ok,
    ⟨⟨rfl,rfl,?_,?_⟩,?_⟩,?_⟩
  · simp (disch := decide) [block9_out,b9_g_46,b9_g_45,b9_g_44,b9_g_43,LogicalShift.Orr.operands]
  · simp (disch := decide) [block9_out,b9_g_46,b9_g_45,b9_g_44,b9_g_43,LogicalShift.Orr.operands]
  · intro l lo hi ne1 ne2
    simp (disch := omega) [block9_out,b9_g_46,b9_g_45,b9_g_44,b9_g_43,LogicalShift.Orr.operands]
  · simp (disch := decide) [block9_out,b9_g_46,b9_g_45,b9_g_44,b9_g_43,LogicalShift.Orr.operands,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,h.fp,sub136,moveX,delta,read64] <;>
      repeat' first | rfl | constructor

theorem setup47 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 47) (pcAt base 51) (atSnap s t) (atSnap s u) ∧
      Setup t u 27 0 ∧
      u.g[0] = u.sp + 200#64 ∧ u.g[1] = u.sp + 264#64 ∧ u.g[2] = u.sp + 360#64 ∧ u.g[27] = t.g[21] - t.g[0] := by
  refine ⟨block10_out base t.g t.sp t.fl t.V,
    block10 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨rfl,rfl,?_,?_⟩,?_⟩,?_⟩
  · simp (disch := decide) [block10_out,b10_g_51,b10_g_50,b10_g_49,b10_g_48]
  · simp (disch := decide) [block10_out,b10_g_51,b10_g_50,b10_g_49,b10_g_48]
  · intro l lo hi ne1 ne2
    simp (disch := omega) [block10_out,b10_g_51,b10_g_50,b10_g_49,b10_g_48]
  · simp (disch := decide) [block10_out,b10_g_51,b10_g_50,b10_g_49,b10_g_48,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,h.fp,sub40,sub136,delta,read64] <;>
      repeat' first | rfl | constructor

theorem setup52 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 52) (pcAt base 55) (atSnap s t) (atSnap s u) ∧
      Setup t u 0 0 ∧
      u.g[0] = u.sp + 200#64 ∧ u.g[1] = u.sp + 200#64 ∧ u.g[2] = u.sp + 328#64 := by
  refine ⟨block11_out base t.g t.sp t.fl t.V,
    block11 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨rfl,rfl,?_,?_⟩,?_⟩,?_⟩
  · simp (disch := decide) [block11_out,b11_g_55,b11_g_54,b11_g_53]
  · simp (disch := decide) [block11_out,b11_g_55,b11_g_54,b11_g_53]
  · intro l lo hi ne1 ne2
    simp (disch := omega) [block11_out,b11_g_55,b11_g_54,b11_g_53]
  · simp (disch := decide) [block11_out,b11_g_55,b11_g_54,b11_g_53,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,h.fp,sub72] <;>
      repeat' first | rfl | constructor

theorem setup56 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 56) (pcAt base 58) (atSnap s t) (atSnap s u) ∧
      Setup t u 0 0 ∧
      u.g[0] = u.sp + 296#64 ∧ u.g[1] = u.sp + 296#64 := by
  refine ⟨block12_out base t.g t.sp t.fl t.V,
    block12 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨rfl,rfl,?_,?_⟩,?_⟩,?_⟩
  · simp (disch := decide) [block12_out,b12_g_58,b12_g_57]
  · simp (disch := decide) [block12_out,b12_g_58,b12_g_57]
  · intro l lo hi ne1 ne2
    simp (disch := omega) [block12_out,b12_g_58,b12_g_57]
  · simp (disch := decide) [block12_out,b12_g_58,b12_g_57,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,h.fp,sub104] <;>
      repeat' first | rfl | constructor

theorem setup59 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 59) (pcAt base 62) (atSnap s t) (atSnap s u) ∧
      Setup t u 0 0 ∧
      u.g[0] = u.sp + 232#64 ∧ u.g[1] = u.sp + 296#64 ∧ u.g[2] = u.sp + 200#64 := by
  refine ⟨block13_out base t.g t.sp t.fl t.V,
    block13 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨rfl,rfl,?_,?_⟩,?_⟩,?_⟩
  · simp (disch := decide) [block13_out,b13_g_62,b13_g_61,b13_g_60]
  · simp (disch := decide) [block13_out,b13_g_62,b13_g_61,b13_g_60]
  · intro l lo hi ne1 ne2
    simp (disch := omega) [block13_out,b13_g_62,b13_g_61,b13_g_60]
  · simp (disch := decide) [block13_out,b13_g_62,b13_g_61,b13_g_60,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,h.fp,sub104,sub168] <;>
      repeat' first | rfl | constructor

theorem setup63 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 63) (pcAt base 64) (atSnap s t) (atSnap s u) ∧
      Setup t u 0 0 ∧
      u.g[0] = u.sp + 232#64 := by
  refine ⟨block14_out base t.g t.sp t.fl t.V,
    block14 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨rfl,rfl,?_,?_⟩,?_⟩,?_⟩
  · simp (disch := decide) [block14_out,b14_g_64]
  · simp (disch := decide) [block14_out,b14_g_64]
  · intro l lo hi ne1 ne2
    simp (disch := omega) [block14_out,b14_g_64]
  · simp (disch := decide) [block14_out,b14_g_64,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,h.fp,sub168] <;>
      repeat' first | rfl | constructor

theorem setup65 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 65) (pcAt base 67) (atSnap s t) (atSnap s u) ∧
      Setup t u 28 0 ∧
      u.g[0] = u.sp + 232#64 ∧ u.g[28] = t.g[21] - t.g[0] := by
  refine ⟨block15_out base t.g t.sp t.fl t.V,
    block15 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨rfl,rfl,?_,?_⟩,?_⟩,?_⟩
  · simp (disch := decide) [block15_out,b15_g_67,b15_g_66]
  · simp (disch := decide) [block15_out,b15_g_67,b15_g_66]
  · intro l lo hi ne1 ne2
    simp (disch := omega) [block15_out,b15_g_67,b15_g_66]
  · simp (disch := decide) [block15_out,b15_g_67,b15_g_66,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,h.fp,sub168,delta,read64] <;>
      repeat' first | rfl | constructor

theorem setup68 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 68) (pcAt base 71) (atSnap s t) (atSnap s u) ∧
      Setup t u 21 0 ∧
      u.g[0] = u.sp + 200#64 ∧ u.g[1] = u.sp + 232#64 ∧ u.g[21] = t.g[0] := by
  refine ⟨block16_out base t.g t.sp t.fl t.V,
    block16 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨rfl,rfl,?_,?_⟩,?_⟩,?_⟩
  · simp (disch := decide) [block16_out,b16_g_71,b16_g_70,b16_g_69,LogicalShift.Orr.operands]
  · simp (disch := decide) [block16_out,b16_g_71,b16_g_70,b16_g_69,LogicalShift.Orr.operands]
  · intro l lo hi ne1 ne2
    simp (disch := omega) [block16_out,b16_g_71,b16_g_70,b16_g_69,LogicalShift.Orr.operands]
  · simp (disch := decide) [block16_out,b16_g_71,b16_g_70,b16_g_69,LogicalShift.Orr.operands,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,h.fp,sub168,moveX,read64] <;>
      repeat' first | rfl | constructor

theorem setup72 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 72) (pcAt base 75) (atSnap s t) (atSnap s u) ∧
      Setup t u 0 0 ∧
      u.g[0] = u.sp + 232#64 ∧ u.g[1] = u.sp + 200#64 ∧ u.g[2] = t.g[21] := by
  refine ⟨block17_out base t.g t.sp t.fl t.V,
    block17 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨⟨rfl,rfl,?_,?_⟩,?_⟩,?_⟩
  · simp (disch := decide) [block17_out,b17_g_75,b17_g_74,b17_g_73,LogicalShift.Orr.operands]
  · simp (disch := decide) [block17_out,b17_g_75,b17_g_74,b17_g_73,LogicalShift.Orr.operands]
  · intro l lo hi ne1 ne2
    simp (disch := omega) [block17_out,b17_g_75,b17_g_74,b17_g_73,LogicalShift.Orr.operands]
  · simp (disch := decide) [block17_out,b17_g_75,b17_g_74,b17_g_73,LogicalShift.Orr.operands,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read29,h.fp,sub168,moveX,read64] <;>
      repeat' first | rfl | constructor

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
