/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitRekey

/-! Copy the updated V and store the second separator at the same address. -/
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


structure Second (c : Call) (s : Rfc6979State) (t : StateSnap) : Prop extends Prefix c s.k s.v t where
  len : (low t.g[20]).toNat = c.length

variable {E : Env} {base : BitVec 64} {c : Call} {t : StateSnap}

section
attribute [local simp] block13_out b13_g_65 LogicalShift.Orr.operands

theorem secondCopy (im : Image E base) (start : Start E c)
    (a : Copy.Access E c.s₀ c.dst c.buf 32) (s : Rfc6979State) :
    Contract E (pcAt base 64) (pcAt base 69) (holds c.s₀ (Updated c s 0))
      (holds c.s₀ (Second c (c.step s 0))) := by
  apply fromHolds
  intro v h
  let w := block13_out base v.g v.sp v.fl v.V
  have r (i : Fin 31) (lo : 19 ≤ i.val) : w.g[i.val] = v.g[i.val] := by
    simp (disch := omega) [w]
  have p := h.toPair.writePrefix (u := w) start rfl (r 19 (by decide))
    (fun i lo _ => r i (by omega)) (fun _ _ => rfl)
  have src : w.g[8] = c.dst := by simp (disch := decide) [w,Next.moveX,read64,h.dst]
  have dest : w.g[21] = c.buf := (r 21 (by decide)).trans (h.cursor rfl)
  have count : (w.g[22].setWidth 32).toNat = 32 := by
    rw [show w.g[22] = v.g[22] from r 22 (by decide)]
    exact h.size rfl
  rw [← src,← dest] at a
  have edges := Copy.CtRfc6979Init.edges14 E c.s₀ base im.good im.det im.code
    (im.low 65 (by decide)) w (c.step s 0).v (by decide) a
  have data : Buffer w.V w.g[8] (c.step s 0).v := by rw [src]; exact p.val
  refine Contract.seq (block13 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code {}) ?_
  refine Contract.conseq (fun _ q => q) (edges.run data count) ?_
  rintro _ ⟨z,post,snap⟩
  refine ⟨z,⟨prefixCopy start p post dest (post.saved 19 (by decide) (by decide)
    (by decide) (by decide)) ?_,?_⟩,snap⟩
  · intro i lo hi
    apply post.saved <;> simp <;> omega
  · have same : z.g[20] = v.g[20] :=
      (post.saved 20 (by decide) (by decide) (by decide) (by decide)).trans (r 20 (by decide))
    rw [same]
    exact h.len
end

attribute [local simp] block15_out b15_g_74 b15_g_73 b15_g_72 b15_g_71 b15_g_70
  LogicalShift.Orr.operands

theorem oneStore (base : BitVec 64) (t : StateSnap) :
    (block15_out base t.g t.sp t.fl t.V).V = Copy.put t.V (t.sp + 79#64) 1#8 := by
  let x := b15_g_74 base t.g t.sp t.fl t.V
  have one : x[8] = 1#64 := by
    have wide (v : BitVec 32) :
        MoveWide.moveResult .MoveWideOp_Z 0#2 1#16 v =
        MoveWide.moveResult .MoveWideOp_Z 0#2 1#16 0#32 := rfl
    simp (disch := decide) [x,IsaWitness.Release.Export.KitL1.moveWideG,Walk.WordResult.read,wide]
    <;> rfl
  change Walk.patch t.V (t.sp + 79#64) 1
    (fun j => (x[8].extractLsb' 0 8).extractLsb' (8*j) 8) = _
  rw [one]
  funext q
  unfold Copy.put Walk.patch
  split
  · rename_i h
    rw [show (q - (t.sp + 79#64)).toNat = 0 by omega]
    rfl
  · rfl

theorem secondTag (base : BitVec 64) (start : Start E c) {s : Rfc6979State} (h : Second c s t) :
    Update c s 1 (block15_out base t.g t.sp t.fl t.V) := by
  let z := block15_out base t.g t.sp t.fl t.V
  have mem : z.V = Copy.put t.V (c.buf + 32#64) (1 : UInt8).toBitVec := by
    have eq := oneStore base t
    rw [show t.sp + 79#64 = c.buf + 32#64 by rw [h.sp,Call.buf,BitVec.add_assoc]; rfl] at eq
    exact eq
  have reg (i : Fin 31) (lo : 19 ≤ i.val) : z.g[i.val] = t.g[i.val] := by
    simp (disch := omega) [z]
  have p := writeTag start h.toPair (u := z) (by simp only [z,block15_out])
    (reg 19 (by decide)) (fun i lo _ => reg i (by omega)) mem
  have get (pc : BitVec 64) (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 19#5 (snapRegs pc r t.sp 0#4) = r[19] := rfl
  refine ⟨p,?_,?_,?_,?_,?_,?_,makeInput s 1 h.toPrefix mem p⟩
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get,h.dst]
    <;> rfl
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get,h.dst]
    <;> rfl
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,h.sp,Call.buf]
    <;> rfl
  · simp (disch := decide) [mov,Walk.WordResult.read,h.len]
  · simp (disch := decide) [h.len]
  · intro e; contradiction

theorem tagOne (im : Image E base) (start : Start E c) (w : WriteOK E c.s₀ (c.sp + 79#64) 1)
    (s : Rfc6979State) :
    Contract E (pcAt base 69) (pcAt base 75) (holds c.s₀ (Second c s))
      (holds c.s₀ (Update c s 1)) := by
  apply fromHolds
  intro v h
  refine establish (block15 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code ?_)
    (secondTag base start h)
  rw [h.sp]
  exact ⟨w,start.slots.stack⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
