/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitMAC

/-! Argument setup between each K and V call. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000


variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem KeyDone.keep {s : Rfc6979State} {tag : UInt8} (h : KeyDone c s tag t)
    (sp : u.sp = t.sp) (mem : u.V = t.V)
    (reg : ∀ i : Fin 31, 19 ≤ i.val → i.val ≠ 22 → u.g[i.val] = t.g[i.val]) :
    KeyDone c s tag u := by
  have a := h.toStable.localStep (u := u) sp (reg 19 (by decide) (by decide))
    (fun i lo _ => reg i (by omega) (by omega)) (fun _ _ => by rw [mem])
  refine ⟨⟨⟨a,?_,?_,?_⟩,?_,?_,?_⟩,?_,fun e => (reg 21 (by decide) (by decide)).trans (h.cursor e)⟩
  · rw [mem]; exact h.key
  · rw [mem]; exact h.msg
  · rw [mem]; exact h.data
  · rw [mem]; exact h.val
  · rw [mem]; exact h.mac
  · rw [mem]; exact h.retry
  · rw [show u.g[20] = t.g[20] from reg 20 (by decide) (by decide)]
    exact h.len

section
attribute [local simp] block12_out b12_g_59 b12_g_60 b12_g_61 b12_g_62 b12_g_63
  LogicalShift.Orr.operands

theorem args12 (base : BitVec 64) {s : Rfc6979State} (h : KeyDone c s 0 t) :
    Generate c s 0 (block12_out base t.g t.sp t.fl t.V) := by
  have get (pc : BitVec 64) (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 19#5 (snapRegs pc r t.sp 0#4) = r[19] := rfl
  refine ⟨h.keep rfl rfl ?_,?_,?_,?_,?_,?_⟩
  · intro i lo ne
    simp (disch := omega)
  · simp (disch := decide) [Next.moveX,read64,h.dst]
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get,h.dst]
    <;> rfl
  · simp (disch := decide) [Next.moveX,read64,h.dst]
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG,Walk.WordResult.read,movz]
    <;> decide +kernel
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG,Walk.WordResult.read,movz]
    <;> decide +kernel

theorem rekey0 (im : Image E base) (start : Start E c) (eng : Engine E base c)
    (s : Rfc6979State) :
    Contract E (pcAt base 57) (pcAt base 64) (holds c.s₀ (Update c s 0))
      (holds c.s₀ (Updated c s 0)) := by
  refine Contract.seq (keyCall im start eng 57 (by decide) eng.first s 0)
    (Contract.seq ?_ (valueCall im start eng 63 (by decide) eng.second s 0))
  apply fromHolds
  intro v h
  exact establish (block12 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code {}) (args12 base h)

end

section
attribute [local simp] block16_out b16_g_77 b16_g_78 b16_g_79 b16_g_80
  LogicalShift.Orr.operands

theorem args16 (base : BitVec 64) {s : Rfc6979State} (h : KeyDone c s 1 t) :
    Generate c s 1 (block16_out base t.g t.sp t.fl t.V) := by
  have get (pc : BitVec 64) (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 19#5 (snapRegs pc r t.sp 0#4) = r[19] := rfl
  refine ⟨h.keep rfl rfl ?_,?_,?_,?_,?_,?_⟩
  · intro i lo ne
    simp (disch := omega)
  · simp (disch := decide) [Next.moveX,read64,h.dst]
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get,h.dst]
    <;> rfl
  · simp (disch := decide) [Next.moveX,read64,h.dst]
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG,Walk.WordResult.read,movz]
    <;> decide +kernel
  · intro e; contradiction

theorem rekey1 (im : Image E base) (start : Start E c) (eng : Engine E base c)
    (s : Rfc6979State) :
    Contract E (pcAt base 75) (pcAt base 81) (holds c.s₀ (Update c s 1))
      (holds c.s₀ (Updated c s 1)) := by
  refine Contract.seq (keyCall im start eng 75 (by decide) eng.third s 1)
    (Contract.seq ?_ (valueCall im start eng 80 (by decide) eng.last s 1))
  apply fromHolds
  intro v h
  exact establish (block16 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code {}) (args16 base h)

end

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
