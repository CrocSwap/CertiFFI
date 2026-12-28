/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextMem
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Seed

/-! The retry message begins with a 32-byte copy of the current V. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979NextBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region Walk.RegionLoop
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem Copy.Edges.run {E : Env} {s₀ : State} {pc next : BitVec 64} {r : Copy.Registers}
    {t : StateSnap} {n : Nat} {b : Bytes n} (edges : Copy.Edges E s₀ pc next r t b)
    (buf : Buffer t.V t.g[r.src.val] b)
    (count : (t.g[r.count.val].setWidth 32).toNat = n) :
    Contract E pc next (atSnap s₀ t) (holds s₀ (Copy.Loop r t b n)) := by
  have start : Copy.Loop r t b 0 t := Copy.Loop.start buf count
  have loop := contract_dowhile E pc next
    (fun k => holds s₀ (Copy.Loop r t b (n - 1 - k)))
    (holds s₀ (Copy.Loop r t b n)) (n - 1) edges.back edges.exit
  rw [Nat.sub_self] at loop
  exact Contract.conseq (fun _ p => ⟨t,start,p⟩) loop (fun _ p => p)

namespace Next

abbrev regs : Copy.Registers := ⟨10,8,9,11⟩

structure Ready (c : Call) (t : StateSnap) : Prop extends Pair c c.state.k c.state.v t where
  fromV : t.g[10] = c.src
  toBuf : t.g[8] = c.sp + 15#64
  count : t.g[9] = 32#64

structure Moved (c : Call) (t : StateSnap) : Prop extends Pair c c.state.k c.state.v t where
  copied : Buffer t.V (c.sp + 15#64) c.state.v

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

attribute [local simp] block1_out b1_g_10 b1_g_11 b1_g_12 LogicalShift.Orr.operands

theorem setup (base : BitVec 64) (start : Start E c) (h : Pair c c.state.k c.state.v t) :
    Ready c (block1_out base t.g t.sp t.fl t.V) := by
  have movz (x : BitVec 32) :
      MoveWide.moveResult .MoveWideOp_Z 0#2 32#16 x =
      MoveWide.moveResult .MoveWideOp_Z 0#2 32#16 0#32 := rfl
  refine ⟨h.localStep start rfl ?_ (fun _ _ => rfl),?_,?_,?_⟩
  · intro i lo hi
    simp (disch := omega)
  · simp (disch := decide) [moveX,read64,h.src]
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,h.sp]
    <;> rfl
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG,read,movz]
    <;> decide +kernel

theorem moved (start : Start E c) (h : Ready c t) (loop : Copy.Loop regs t c.state.v 32 u) :
    Moved c u := by
  refine ⟨h.toPair.localStep start loop.stack ?_ ?_,?_⟩
  · intro i lo hi
    apply loop.saved <;> simp <;> omega
  · intro q out
    apply loop.memory
    intro i
    change q ≠ t.g[8] + BitVec.ofNat 64 i.val
    rw [h.toBuf]
    intro eq
    rw [eq] at out
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at out
    omega
  · rw [← h.toBuf]
    exact loop.finish

theorem copy (im : Image E base) (start : Start E c)
    (a : Copy.Access E c.s₀ c.src (c.sp + 15#64) 32) :
    Contract E (pcAt base 9) (pcAt base 16)
      (holds c.s₀ (Pair c c.state.k c.state.v)) (holds c.s₀ (Moved c)) := by
  apply fromHolds
  intro v pre
  let w := block1_out base v.g v.sp v.fl v.V
  have h : Ready c w := setup base start pre
  rw [← h.fromV,← h.toBuf] at a
  have edges := Copy.CtRfc6979Next.edges2 E c.s₀ base im.good im.det im.code
    (im.low 12 (by decide)) w c.state.v (by decide) a
  have data : Buffer w.V w.g[10] c.state.v := by rw [h.fromV]; exact h.v
  have count : (w.g[9].setWidth 32).toNat = 32 := by rw [h.count]; rfl
  refine Contract.seq (block1 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code {}) ?_
  refine Contract.conseq (fun _ p => p) (edges.run data count) ?_
  rintro _ ⟨z,post,snap⟩
  exact ⟨z,moved start h post,snap⟩

end Next
end CertiFFI.Programs.Signer.Function.CTKernel.SHA
end
