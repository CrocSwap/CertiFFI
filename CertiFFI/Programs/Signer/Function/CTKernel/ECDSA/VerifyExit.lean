/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyRegisters
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Key

/-! The last nine instructions before RET restore the saved pairs and
combine scalar validity, coordinate equality and the infinity flag. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaVerifyKeyBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Saves (s : State) (v : Walk.Bytes) (sp : BitVec 64)
    (r : Vector (BitVec 64) 31) : Prop where
  fp : ReadOK s v (sp + 432#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[29] r[30])
  high : ReadOK s v (sp + 448#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[28] r[23])
  mid : ReadOK s v (sp + 464#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[22] r[21])
  low : ReadOK s v (sp + 480#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[20] r[19])

structure Code (E : Env) (base : BitVec 64) : Prop where
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E base
  low : ∀ i, i < Gen.CtEcdsaVerifyKey.count → (pcAt base i).toNat < 2^55

variable {E : Env} {s : State} {base : BitVec 64} {v t : StateSnap}

structure EndState (s : State) (v t : StateSnap) : Prop where
  sp : t.sp = v.sp - 496#64
  saves : Saves s t.V t.sp v.g
  regs : ∀ i : Fin 31, 24 ≤ i.val → i.val < 28 → t.g[i.val] = v.g[i.val]
  frame : ∀ q, beyond v.sp q → t.V q = v.V q

def restoredSnap (base : BitVec 64) (v t : StateSnap) (inf : BitVec 64) :=
  block20_out base t.g t.sp t.fl t.V inf v.g[28] v.g[23] v.g[29] v.g[30]
    v.g[22] v.g[21] v.g[20] v.g[19]

attribute [local simp] restoredSnap block20_out b20_g_92 b20_g_93 b20_g_94 b20_g_95
  b20_g_96 b20_g_97 b20_g_98 b20_g_99 LogicalShift.And.operands

theorem restoredRegs (h : EndState s v t) (base inf : BitVec 64)
    (i : Fin 31) (lo : 19 ≤ i.val) :
    (restoredSnap base v t inf).g[i.val] = v.g[i.val] := by
  by_cases mid : 24 ≤ i.val ∧ i.val < 28
  · simp (disch := omega) [h.regs i mid.1 mid.2]
  have split : i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨
      i.val = 23 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 30 := by omega
  rcases split with e|e|e|e|e|e|e|e <;> simp [e] <;> rfl

theorem restoredValue (base inf : BitVec 64) (v t : StateSnap) :
    (restoredSnap base v t inf).g[0] = t.g[20] &&& (t.g[0] &&& (t.g[21] - inf)) := by
  simp (disch := decide) [band,delta,read64] <;> rfl

theorem epilogue {c : Call} {sig : CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Bytes 64}
    (im : Code E base) (h : EndState c.s₀ v t)
    (inf : BitVec 64) (rd : ReadOK c.s₀ t.V (t.sp + 104#64) 8 inf)
    (align : Mem.Store.isAligned (t.sp + 104#64) 8 = true) (ok : stackOK t.sp 31#5)
    (value : t.g[20] &&& (t.g[0] &&& (t.g[21] - inf)) =
      if c.es.verifyKeyOk c.a.sk c.a.msg sig then 1#64 else 0#64) :
    Contract E (pcAt base 91) (finish base) (atSnap c.s₀ t)
      (holds c.s₀ (BeforeRet v (VerifyPost c.es c.a sig v))) := by
  have mem : Block20Ok E c.s₀ base t.g t.sp t.fl t.V inf v.g[28] v.g[23] v.g[29] v.g[30]
      v.g[22] v.g[21] v.g[20] v.g[19] := by
    constructor <;> try simp [baseOf]
    · exact rd
    · exact align
    · exact ok
    · exact h.saves.high
    · exact ok
    · exact h.saves.fp
    · exact ok
    · exact h.saves.mid
    · exact ok
    · exact h.saves.low
    · exact ok
  have run := block20 E im.good im.det c.s₀ base t.g t.sp t.fl t.V inf
    v.g[28] v.g[23] v.g[29] v.g[30] v.g[22] v.g[21] v.g[20] v.g[19] im.code mem
  refine Contract.conseq (fun _ a => a) run ?_
  intro z hz
  refine ⟨restoredSnap base v t inf,⟨restoredRegs h base inf 30 (by decide),
    ⟨⟨?_,fun i lo _ => restoredRegs h base inf i lo⟩,h.frame,
      (restoredValue base inf v t).trans value⟩⟩,hz⟩
  simp [b20_sp_100,IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  change t.sp + 496#64 = v.sp
  rw [h.sp]
  bv_omega

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
