/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Ram
public import CertiFFI.Card.Interrupt.Stores
public import IsaWitness.ModelIface.Step.Export.RetWriteKeep

/-! The state between the two halves of a crossing pair. After the low half the high half is
again in scope, ready, configured and backed, so the crossing nodes get their premises from facts
at the state before the call. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle (BackedRam)
open IsaWitness.Std.UserView (CycleExecReady)
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

variable {P : VA → Prop} {s t : State} {v w : VA} {c : Cfg} {acc : ArmFull.AccessDescriptor}
  {n al : Nat}

/-- A byte store removes no byte. -/
theorem storeBytes_isSome {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (x : BitVec (8 * n)) {a : Nat} (h : (m.get? a).isSome = true) :
    ((storeBytes m pa x).get? a).isSome = true := by
  unfold storeBytes
  generalize (List.ofFn fun i : Fin n => (pa + i.val, x.extractLsb' (8 * i.val) 8)) = l
  induction l generalizing m with
  | nil => exact h
  | cons p l ih =>
    apply ih
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · rw [← Std.ExtHashMap.get?_eq_getElem?]; exact h

theorem readyOfRegs (regs : t.regs = s.regs) (h : CycleExecReady s) : CycleExecReady t :=
  ⟨IsaWitness.Export.RetWriteKeep.stepReady_same_regs regs h.1, by rw [regs]; exact h.2⟩

/-- What another access at `w` keeps across a step that keeps the walks, the registers and
every present byte. -/
theorem midOf (walk : WalkFrame s t) (regs : t.regs = s.regs)
    (present : ∀ x, (s.mem.get? x).isSome → (t.mem.get? x).isSome)
    (scope : InScope s w acc c) (ready : CycleExecReady s) :
    InScope t w acc c ∧ CycleExecReady t ∧ cfgAt t w = some c :=
  ⟨_root_.IsaWitness.Std.Mem.Store.inScope_transport scope regs (walk.reads w c scope.cfg _) present, readyOfRegs regs ready,
    (walk.cfg w).trans scope.cfg⟩

theorem WriteBacked.after (h : WriteBacked s w n) (walk : WalkFrame s t)
    (present : ∀ x, (s.mem.get? x).isSome → (t.mem.get? x).isSome) : WriteBacked t w n := by
  intro i hi q eq
  rw [walk.write] at eq
  exact ⟨present q (h i hi q eq).1, (h i hi q eq).2⟩

theorem ReadBackedAt.after (h : ReadBackedAt s w n) (walk : WalkFrame s t)
    (present : ∀ x, (s.mem.get? x).isSome → (t.mem.get? x).isSome) : ReadBackedAt t w n := by
  intro i hi q eq
  rw [walk.read] at eq
  exact ⟨present q (h i hi q eq).1, (h i hi q eq).2⟩

/-- A crossing store pair from facts at the state before the call. -/
theorem crossRamAt (sp : SpanAt P v (readHalf n) al) (tables : Tables s)
    (profile : LaneProfile s v (readHalf n) acc c) (pos : 0 < readHalf n)
    (store : StoreAcc acc) (backed : WriteBacked s v (readHalf n))
    (scopeHigh : InScope s (Sail.BitVec.addInt v (readHalf n)) acc c)
    (qtyHigh : inQuantity16 (Sail.BitVec.addInt v (readHalf n)) (readHalf n))
    (backedHigh : WriteBacked s (Sail.BitVec.addInt v (readHalf n)) (readHalf n))
    (ready : CycleExecReady s) : CrossRam s c acc v n := by
  refine crossRamOf profile.cfg profile.quantity profile.width pos profile.gpr store backed
    qtyHigh fun low t post => ?_
  have walk := (storeEffects sp tables profile store (pairOfScalar post)).1
  obtain ⟨alt, _, pa, _, _, _, _, regs, mem, _⟩ := post
  have present : ∀ x, (s.mem.get? x).isSome → (t.mem.get? x).isSome := by
    intro x h
    rw [mem]
    exact storeBytes_isSome _ _ _ (applyUpdate_isSome _ _ _ h)
  obtain ⟨a, b, d⟩ := midOf walk regs present scopeHigh ready
  exact ⟨a, b, d, backedHigh.after walk present⟩

/-- A crossing load pair from facts at the state before the call. -/
theorem crossRamReadAt (tables : Tables s)
    (profile : LaneProfile s v (readHalf n) acc c) (pos : 0 < readHalf n)
    (load : DataLoadAcc acc) (backed : ReadBackedAt s v (readHalf n))
    (scopeHigh : InScope s (Sail.BitVec.addInt v (readHalf n)) acc c)
    (qtyHigh : inQuantity16 (Sail.BitVec.addInt v (readHalf n)) (readHalf n))
    (backedHigh : ReadBackedAt s (Sail.BitVec.addInt v (readHalf n)) (readHalf n))
    (ready : CycleExecReady s) : CrossRamRead s c acc v n := by
  refine crossRamReadOf profile.cfg profile.quantity profile.width pos profile.gpr load backed
    qtyHigh fun low t post => ?_
  have data : (acc.acctype == .AccessType_IFETCH) = false := by rw [profile.gpr]; rfl
  have walk := (readEffects tables profile.cfg data post).1
  obtain ⟨alt, _, pa, _, _, _, _, regs, mem, _⟩ := post
  have present : ∀ x, (s.mem.get? x).isSome → (t.mem.get? x).isSome := by
    intro x h
    rw [mem]
    exact applyUpdate_isSome _ _ _ h
  obtain ⟨a, b, d⟩ := midOf walk regs present scopeHigh ready
  exact ⟨a, b, d, backedHigh.after walk present⟩

end CertiFFI.Card.Interrupt
end
