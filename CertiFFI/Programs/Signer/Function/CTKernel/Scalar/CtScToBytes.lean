/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.ToBytesPlaced
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScToBytesBlocks

/-! Scalar to big-endian bytes through the generated pre-return contract. -/
open IsaWitness.Release.Export.SvebM1b (pair16)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
open CertiFFI.Math.Limbs4 Scalar.Math SimStep CondSubN SnapEval
open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Card.Rules.Release.Export
open Gen.CtScToBytesBlocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (t : Limbs4)


open SvebM1b

theorem preserved (r : Nat) (hr : r < 31) (lo : 19 ≤ r) :
    (b0_g_82 base g sp fl V t.d0 t.d1 t.d2 t.d3)[r] = g[r] := by
  simp (disch := omega) only [b0_g_82,b0_g_80,b0_g_78,b0_g_76,b0_g_74,b0_g_72,b0_g_70,b0_g_68,
    b0_g_66,b0_g_64,b0_g_62,b0_g_60,b0_g_58,b0_g_57,b0_g_55,b0_g_53,
    b0_g_50,b0_g_48,b0_g_46,b0_g_45,b0_g_43,b0_g_41,b0_g_39,b0_g_38,
    b0_g_35,b0_g_33,b0_g_32,b0_g_31,
    gpr_set_ne,keep36,frame30]

variable {E : Env} {s₀ : State} {p : BitVec 64}

theorem writeOne (wr : ∀ i, i < 32 → WriteOK E s₀ (p + BitVec.ofNat 64 i) 1)
    {v : Vector (BitVec 64) 31} {s : BitVec 64} {o : BitVec 12} {r : BitVec 5}
    (hi : o.toNat < 32) (addr : v[0] = p) :
    WriteOK E s₀ (baseOf v s 0#5 + LoadStore.StrbImmU.offset ⟨o,0,r⟩) 1 := by
  rw [← addr] at wr
  exact wr o.toNat hi

theorem access (rPtr aPtr : BitVec 64) (hx0 : g[0] = rPtr) (hx1 : g[1] = aPtr)
    (rd0 : ReadOK s₀ V aPtr 16 (pair16 t.d0 t.d1))
    (rd1 : ReadOK s₀ V (aPtr + 16#64) 16 (pair16 t.d2 t.d3))
    (wr : ∀ i, i < 32 → WriteOK E s₀ (rPtr + BitVec.ofNat 64 i) 1) :
    Block0Ok E s₀ base g sp fl V t.d0 t.d1 t.d2 t.d3 := by
  constructor
  · simp (disch := decide) [baseOf_gpr,b0_g_1,hx1]
    change ReadOK s₀ V (aPtr + 0#64) 16 _
    rw [BitVec.add_zero]
    exact rd0
  · simp (disch := decide) [baseOf_gpr,b0_g_16,b0_g_15,b0_g_14,b0_g_13,b0_g_12,b0_g_11,b0_g_10,b0_g_9,
    b0_g_8,b0_g_7,b0_g_6,b0_g_5,b0_g_4,b0_g_3,b0_g_2,b0_g_1,Conditional.Csinc.operands,hx1]
    <;> exact rd1
  all_goals
    refine writeOne wr (by decide) ?_
    simp (disch := decide) only [b0_g_82,b0_g_80,b0_g_78,b0_g_76,b0_g_74,b0_g_72,b0_g_70,b0_g_68,
    b0_g_66,b0_g_64,b0_g_62,b0_g_60,b0_g_58,b0_g_57,b0_g_55,b0_g_53,
    b0_g_50,b0_g_48,b0_g_46,b0_g_45,b0_g_43,b0_g_41,b0_g_39,b0_g_38,
    b0_g_35,b0_g_33,b0_g_32,b0_g_31,
      gpr_set_ne,keep36,frame30,hx0]

theorem ct_sc_to_bytes_contract (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)
    (base : BitVec 64) (code : Gen.CtScToBytesBlocks.CodeAt E base)
    (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Walk.Bytes)
    (rPtr aPtr : BitVec 64) (a : Limbs4) (hx0 : g[0] = rPtr) (hx1 : g[1] = aPtr)
    (rd0 : ReadOK s₀ V aPtr 16 (pair16 a.d0 a.d1))
    (rd1 : ReadOK s₀ V (aPtr + 16#64) 16 (pair16 a.d2 a.d3))
    (wr : ∀ i, i < 32 → WriteOK E s₀ (rPtr + BitVec.ofNat 64 i) 1) :
    ∃ (g' : Vector (BitVec 64) 31) (fl' : Option (BitVec 4)),
      (∀ r (hr : r < 31), 19 ≤ r → g'[r]'hr = g[r]'hr) ∧
      Contract E (pcAt base 0) (pcAt base 91)
        (atState s₀ g sp fl V)
        (atState s₀ g' sp fl' (patchBytes32 V rPtr (scToBytes a))) := by
  have ok := access base g sp fl V a rPtr aPtr hx0 hx1 rd0 rd1 wr
  refine ⟨_,some (b0_fl_27 base g sp fl V a.d0 a.d1 a.d2 a.d3),
    preserved base g sp fl V a,?_⟩
  rw [← hx0,← placed base g sp fl V a]
  exact block0 E good det s₀ base g sp fl V a.d0 a.d1 a.d2 a.d3 code ok

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
end
