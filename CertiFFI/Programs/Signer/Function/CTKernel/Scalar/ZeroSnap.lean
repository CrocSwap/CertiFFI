/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Math.Limbs4
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZeroBlocks
public import CertiFFI.Card.Walk.SnapshotCall
public import CertiFFI.Card.Walk.Compare
public import CertiFFI.Card.Walk.WordResult

/-! Snapshot form of the scalar zero test. Both loads use their actual
address and leave the full memory view unchanged at the return site. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.ZeroSnap
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtScIsZeroBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Math.Limbs4
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (a : Limbs4)

def out := block0_out base g sp fl V a.d0 a.d1 a.d2 a.d3

attribute [local simp] b0_g_1 b0_g_2 b0_g_3 b0_g_4 b0_g_5 b0_g_6 b0_g_7
  LogicalShift.Orr.operands Conditional.Csinc.operands

private theorem orX (r : Vector (BitVec 64) 31) (dst x y : BitVec 5) :
    (LogicalShift.result .LogicalOp_ORR false ⟨1#1,dst,x,y,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr r)).1 =
      IsaWitness.Release.Export.KitL1.rd64G x r ||| IsaWitness.Release.Export.KitL1.rd64G y r := by
  change IsaWitness.Release.Export.KitL1.rd64G x r ||| (IsaWitness.Release.Export.KitL1.rd64G y r <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero]

private theorem select (pc : BitVec 64) (f : BitVec 4) :
    IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands ⟨0,31,1,31,0⟩)
      (snapRegs pc g sp f) = if Sail.BitVec.extractLsb f 2 2 = 1#1 then 1#64 else 0#64 := by
  unfold IsaWitness.Release.Export.KitL1.selectU
  change Conditional.selectValue true false (!(Sail.BitVec.extractLsb f 2 2 == 1#1)) _ _ = _
  split <;> rename_i h
  · rw [beq_iff_eq.mpr h]
    rfl
  · rw [beq_eq_false_iff_ne.mpr h]
    rfl

private theorem aggregate :
    (b0_g_5 base g sp fl V a.d0 a.d1 a.d2 a.d3)[8] = a.d0 ||| a.d1 ||| a.d2 ||| a.d3 := by
  simp (disch := decide) [orX,read64]
  simp only [BitVec.or_comm a.d1 a.d0,BitVec.or_assoc]

private theorem selectCmp (p q : BitVec 64) (r : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands ⟨0,31,1,31,0⟩)
      (snapRegs q r sp (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨1,31,8,0,0⟩ (snapRegs p g sp 0#4)).2) =
      if g[8] = 0#64 then 1#64 else 0#64 := by
  rw [select,IsaWitness.Release.Export.Walk.Counter.subsImm64 _ _ rfl]
  change (if BitVec.ofBool (g[8] == 0#64) = 1#1 then 1#64 else 0#64) = _
  by_cases h : g[8] = 0#64
  · rw [h]; rfl
  · rw [beq_eq_false_iff_ne.mpr h,ite_eq_right h]; rfl

theorem result :
    (out base g sp fl V a).g[0] = if a.val = 0 then 1#64 else 0#64 := by
  have h := selectCmp (b0_g_5 base g sp fl V a.d0 a.d1 a.d2 a.d3) sp
    (pcAt base 5) (pcAt base 6) (b0_g_6 base g sp fl V a.d0 a.d1 a.d2 a.d3)
  rw [aggregate] at h
  rw [← isZero_spec]
  unfold isZero
  rw [ctU64IsZero_spec]
  have set0 (r : Vector (BitVec 64) 31) (x : BitVec 64) :
      (r.setIfInBounds (Conditional.Csinc.operands ⟨0,31,1,31,0⟩).Rd.toNat x)[0] = x := by
    simp
  simp only [out,block0_out,b0_g_7,set0,b0_fl_6]
  exact h

theorem regs (i : Fin 31) (lo : 19 ≤ i.val) :
    (out base g sp fl V a).g[i.val] = g[i.val] := by
  simp (disch := omega) [out,block0_out]

theorem contract {E : Env} {s₀ : State} (good : E.Safe) (det : CodeDet E.code)
    (code : CodeAt E base)
    (lo : ReadOK s₀ V g[0] 16 (IsaWitness.Release.Export.SvebM1b.pair16 a.d0 a.d1))
    (hi : ReadOK s₀ V (g[0] + 16#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 a.d2 a.d3)) :
    Contract E (pcAt base 0) (pcAt base 7) (atState s₀ g sp fl V)
      (atSnap s₀ (out base g sp fl V a)) := by
  apply block0 E good det s₀ base g sp fl V a.d0 a.d1 a.d2 a.d3 code
  constructor <;> simp (disch := decide) [baseOf,read64]
  · change ReadOK s₀ V (g[0] + 0#64) 16 _
    rw [BitVec.add_zero]; exact lo
  · exact hi

structure Post (t : StateSnap) (x : Limbs4) (u : StateSnap) : Prop where
  value : u.g[0] = if x.val = 0 then 1#64 else 0#64
  regs : ∀ i : Fin 31, 19 ≤ i.val → u.g[i.val] = t.g[i.val]
  sp : u.sp = t.sp
  mem : u.V = t.V

theorem returns {E : Env} {s₀ : State} {w : BitVec 32} (t : StateSnap)
    (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (ret : E.code (pcAt base 7) (Gen.CtScIsZero.words 7))
    (resume : E.code t.g[30] w) (low : t.g[30].toNat < 2^55)
    (lo : ReadOK s₀ t.V t.g[0] 16 (IsaWitness.Release.Export.SvebM1b.pair16 a.d0 a.d1))
    (hi : ReadOK s₀ t.V (t.g[0] + 16#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 a.d2 a.d3)) :
    Contract E (pcAt base 0) t.g[30] (atSnap s₀ t) (holds s₀ (Post t a)) := by
  have post : Post t a (out base t.g t.sp t.fl t.V a) :=
    ⟨result base t.g t.sp t.fl t.V a,regs base t.g t.sp t.fl t.V a,
      by simp only [out,block0_out],by simp only [out,block0_out]⟩
  rw [show Gen.CtScIsZero.words 7 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  refine Contract.seq (establish (contract base t.g t.sp t.fl t.V a good det code lo hi) post)
    (returnThroughLR good det ret resume low ?_ ?_)
  · exact fun _ p => p.regs 30 (by decide)
  · exact fun _ p => ⟨p.value,p.regs,p.sp,p.mem⟩

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.ZeroSnap
end
