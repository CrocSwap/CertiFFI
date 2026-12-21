/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextGenerate

/-! Copy the generated V to the output without changing the two state halves. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979NextBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

abbrev outputRegs : Copy.Registers := ⟨8,20,21,9⟩

structure Destination (E : Env) (c : Call) : Prop where
  copy : Copy.Access E c.s₀ c.src c.dst 32
  stack : ∀ i, i < 96 → 32 ≤ (c.sp + BitVec.ofNat 64 i - c.dst).toNat
  state : ∀ i, i < 68 → 32 ≤ (c.src + BitVec.ofNat 64 i - c.dst).toNat

structure Sent (c : Call) (t : StateSnap) : Prop extends Stable c t where
  data : Buffer t.V c.dst (Hmac.generate c.state).1
  v : Buffer t.V c.src (Hmac.generate c.state).1
  k : Buffer t.V (c.src + 32#64) (Hmac.generate c.state).2.k

variable {c : Call} {E : Env} {base : BitVec 64} {t u : StateSnap}

theorem sent (a : Destination E c)
    (h : Generated c (Hmac.generate c.state).2.k (Hmac.generate c.state).1 t)
    (loop : Copy.Loop outputRegs t (Hmac.generate c.state).1 32 u) :
    Sent c u := by
  have mem (q : BitVec 64) (far : 32 ≤ (q - c.dst).toNat) : u.V q = t.V q := by
    apply loop.memory
    intro i
    change q ≠ t.g[20] + BitVec.ofNat 64 i.val
    rw [h.dst]
    intro e
    rw [e] at far
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far
    omega
  refine ⟨⟨loop.stack.trans h.sp,(loop.saved 19 (by decide) (by decide) (by decide) (by decide)).trans
    h.src,?_,?_,fun q out st dst => (mem q dst).trans (h.frame q out st dst)⟩,?_,?_,?_⟩
  · intro i lo hi
    refine Eq.trans ?_ (h.regs i lo hi)
    apply loop.saved <;> simp <;> omega
  · apply h.saved.transfer
    exact fun j _ hi => mem _ (a.stack j hi)
  · rw [← h.dst]
    exact loop.finish
  · intro i
    exact (mem _ (a.state i.val (by omega))).trans (h.v i)
  · intro i
    refine (mem _ ?_).trans (h.k i)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact a.state _ (by omega)

theorem send (im : Image E base) (a : Destination E c) :
    Contract E (pcAt base 33) (pcAt base 38)
      (holds c.s₀ (Generated c (Hmac.generate c.state).2.k (Hmac.generate c.state).1))
      (holds c.s₀ (Sent c)) := by
  apply fromHolds
  intro v h
  let w := block6_out base v.g v.sp v.fl v.V
  have r (i : Fin 31) (lo : 19 ≤ i.val) : w.g[i.val] = v.g[i.val] := by
    simp (disch := omega) [w,block6_out,b6_g_34,LogicalShift.Orr.operands]
  have src : w.g[8] = c.src := by
    simp (disch := decide) [w,block6_out,b6_g_34,LogicalShift.Orr.operands,moveX,read64,h.src]
  have start : Generated c (Hmac.generate c.state).2.k (Hmac.generate c.state).1 w :=
    ⟨h.toPair.setup rfl rfl (fun i lo _ _ => r i lo),(r 21 (by decide)).trans h.count⟩
  have req := a.copy
  rw [← src,← start.dst] at req
  have edges := Copy.CtRfc6979Next.edges7 E c.s₀ base im.good im.det im.code
    (im.low 34 (by decide)) w (Hmac.generate c.state).1 (by decide) req
  have data : Buffer w.V w.g[8] (Hmac.generate c.state).1 := by rw [src]; exact start.v
  have count : (w.g[21].setWidth 32).toNat = 32 := by rw [start.count]; rfl
  refine Contract.seq (block6 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code {}) ?_
  refine Contract.conseq (fun _ p => p) (edges.run data count) ?_
  rintro _ ⟨z,post,snap⟩
  exact ⟨z,sent a start post,snap⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
end
