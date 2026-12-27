/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.ByteBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step

/-! Permissions for a field call inside a larger stack allocation. The callee
uses the bytes below its incoming SP. A caller may place 32-byte operands
at any multiple of eight above that SP, including across pair boundaries. -/
open IsaWitness.Release.Export.KitMem (InFoot)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

/-- All memory permissions needed by the FE loads, pair stores and single stores. -/
structure Operand (E : Env) (s : State) (sp p : BitVec 64) : Prop where
  read : FeReadAccess s p
  write : FeWrite8Access E s p
  above : sp.toNat ≤ p.toNat

/-- The deepest frame is inversion, with 224 local bytes and 144 nested bytes. -/
structure Scratch (E : Env) (s : State) (sp : BitVec 64) (capacity : Nat) : Prop where
  room : capacity ≤ sp.toNat
  stack : ByteBudget E s (sp - BitVec.ofNat 64 capacity) capacity

variable {E : Env} {s : State} {sp p base : BitVec 64} {n d cap : Nat}

/-- Byte-level permissions are needed for STR and for register pairs
straddling two 16-byte slots. -/
theorem bufferAt (h : ByteBudget E s p n) (k : Nat) (fit : 8*k + 32 ≤ n) :
    FE.FeReadAccess s (p + BitVec.ofNat 64 (8*k)) ∧
    FE.FeWrite8Access E s (p + BitVec.ofNat 64 (8*k)) := by
  have al := h.align8_at k
  have low : (p + BitVec.ofNat 64 (8*k)).toNat + 32 ≤ 2^55 := by
    have := h.low
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨(h.write _ _ fit).2,al,low⟩,⟨⟨?_,al,low,(h.write _ _ fit).1.2⟩,?_⟩⟩
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (h.write _ _ (by omega)).1.1
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (h.write _ _ (by omega)).1.1

theorem Scratch.frame (h : Scratch E s sp 368) (d : Nat) (size : d ≤ 368) (aligned : 16 ∣ d) :
    ByteBudget E s (sp - BitVec.ofNat 64 d) d := by
  have hfit : 16 * ((368 - d) / 16) + d = 368 := by omega
  have ha : sp - 368#64 + BitVec.ofNat 64 (16 * ((368 - d) / 16)) =
      sp - BitVec.ofNat 64 d := by
    have he : BitVec.ofNat 64 (16 * ((368 - d) / 16)) + BitVec.ofNat 64 d = 368#64 := by
      rw [← BitVec.ofNat_add,hfit]
    rw [← he]
    bv_omega
  exact ha ▸ h.stack.slice _ d (Nat.le_of_eq hfit)

theorem Scratch.input (h : Scratch E s sp cap) (op : Operand E s sp p) (size : d ≤ cap) :
    ∀ j < 32, ¬ InFoot (sp - BitVec.ofNat 64 d) d (p + BitVec.ofNat 64 j) := by
  intro j hj
  rintro ⟨i,hi,tag⟩
  have room := h.room
  have low := op.read.low
  have above := op.above
  have hp : (p + BitVec.ofNat 64 j).toNat = p.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hs : (sp - BitVec.ofNat 64 d + BitVec.ofNat 64 i).toNat = sp.toNat - d + i := by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]; omega
  have eq := tagEq_low_toNat (a := p + BitVec.ofNat 64 j)
    (b := sp - BitVec.ofNat 64 d + BitVec.ofNat 64 i) (by omega) (by omega) tag
  omega

theorem Scratch.output (h : Scratch E s sp cap) (op : Operand E s sp p) (size : d ≤ cap) :
    ∀ i < d, ¬ InFoot p 32 (sp - BitVec.ofNat 64 d + BitVec.ofNat 64 i) := by
  intro i hi
  rintro ⟨j,hj,tag⟩
  exact h.input op size j hj ⟨i,hi,Eq.symm tag⟩

/-- Place the incoming SP at an arbitrary aligned offset in the entry stack. -/
theorem scratchAt (h : ByteBudget E s base n) (k : Nat)
    (d : Nat) (aligned : 16 ∣ d) (room : d ≤ 16 * k) (fit : 16 * k ≤ n) :
    Scratch E s (base + BitVec.ofNat 64 (16 * k)) d := by
  have low := h.low
  have eq : base + BitVec.ofNat 64 (16 * k) - BitVec.ofNat 64 d =
      base + BitVec.ofNat 64 (16*(k-d/16)) := by
    rw [show 16 * k = 16*(k-d/16) + d by omega, BitVec.ofNat_add]
    bv_omega
  constructor
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · rw [eq]; exact h.slice _ _ (by omega)

/-- The same stack supplies each operand, including at an offset of 8 mod 16. -/
theorem operandAt (h : ByteBudget E s base n) (k i : Nat)
    (above : 16 * k ≤ 8 * i) (fit : 8 * i + 32 ≤ n) :
    Operand E s (base + BitVec.ofNat 64 (16 * k)) (base + BitVec.ofNat 64 (8 * i)) := by
  have bound := h.low
  have perms := bufferAt h i fit
  refine ⟨perms.1,perms.2,?_⟩
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
