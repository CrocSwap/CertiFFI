/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedCount

/-! Equations at a reached instruction boundary. The preceding recorded
contract supplies the snapshot. No instruction is inferred from a log. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Transfer
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false

abbrev Word := BitVec 64

variable {s₀ s : State} {t : StateSnap} {a b x y : Word}

theorem reg (h : atSnap s₀ t s) (r : Fin 31) (eq : t.g[r] = x) :
    s.regs.gpr[r] = x := by rw [h.2.1, eq]

theorem stack (h : atSnap s₀ t s) (eq : t.sp = x) :
    s.regs.SP_EL0 = x := h.2.2.1.trans eq

theorem flags (h : atSnap s₀ t s) {f : BitVec 4} (eq : t.fl = some f) :
    flagsMatch (some f) s := eq ▸ h.2.2.2.1

theorem base (h : atSnap s₀ t s) (r : BitVec 5) (eq : baseOf t.g t.sp r = a) :
    baseOf s.regs.gpr s.regs.SP_EL0 r = a := by rw [h.2.1, h.2.2.1, eq]

theorem address {k d : Int} (ha : a = b + BitVec.ofInt 64 k)
    (hd : x = BitVec.ofInt 64 d) :
    a + x = b + BitVec.ofInt 64 (k + d) := by
  rw [ha, hd, BitVec.add_assoc, BitVec.ofInt_add]

theorem postIndex {k d : Int} (ha : a = b + BitVec.ofInt 64 k)
    (hd : x = BitVec.ofInt 64 d) :
    a = b + BitVec.ofInt 64 k ∧ a + x = b + BitVec.ofInt 64 (k + d) :=
  ⟨ha, address ha hd⟩

theorem advance (off stride : Int) (i : Nat)
    (ha : a = b + BitVec.ofInt 64 (off + stride * (i : Int))) :
    a + BitVec.ofInt 64 stride =
      b + BitVec.ofInt 64 (off + stride * ((i + 1 : Nat) : Int)) := by
  rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one, ← Int.add_assoc]
  exact address ha rfl

theorem accumulate {α : Type} (model : List α → Word) (term : α → Word)
    (step : ∀ p z, model p + term z = model (p ++ [z]))
    (p : List α) (z : α) (acc : x = model p) (load : y = term z) :
    x + y = model (p ++ [z]) := by rw [acc, load, step]

/-- Bind the actual prefix endpoint, keeping its cost and access record. -/
theorem reached {plan : AccessPlan} {E : Env} {scope : Word → Prop}
    {pc next : Word} {P : State → Prop} {n : Nat}
    (run : RecordedContractN plan E scope n pc next P (atSnap s₀ t))
    {Q : State → Prop} (project : ∀ u, At E next u → atSnap s₀ t u → Q u) :
    RecordedContractN plan E scope n pc next P (fun u => atSnap s₀ t u ∧ Q u) := by
  intro u start pre
  obtain ⟨v, path, stop, snap, log⟩ := run u start pre
  exact ⟨v, path, stop, ⟨snap, project v stop snap⟩, log⟩

end CertiFFI.Card.Entry.CallSafety.Transfer
end
