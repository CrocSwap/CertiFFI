/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Effect
public import IsaWitness.Release.Export.TwoRunMachineTop

/-! The physical shape of a completed store, and the local memory obligations of an attempt
that follow from it. A store that faulted after its low half has the same shape on that half. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Step.Export.PairRetrySupply
set_option autoImplicit false

/-- Bytes `byte j` were installed at `pa + j`; every other physical byte outside the
descriptor bytes `desc` is unchanged. -/
structure Stored (s t : State) (pa n : Nat) (byte : Nat → BitVec 8) (desc : Nat → Prop) :
    Prop where
  inside : ∀ j < n, t.mem.get? (pa + j) = some (byte j)
  outside : ∀ q, ¬ (pa ≤ q ∧ q < pa + n) → ¬ desc q → t.mem.get? q = s.mem.get? q

/-- The descriptor bytes a translation alternative may update. -/
def descOf (alt : Alt) (q : Nat) : Prop :=
  ∃ lu, alt.update = some lu ∧ lu.addr ≤ q ∧ q < lu.addr + 8

/-- One model store, with unchanged memory before and after it in the cycle. -/
theorem Stored.of_post {s u fin t : State} {r : Result} {ee : Bool} {n : Nat}
    {v : BitVec (8 * n)} (post : StorePost u r ee n v fin) (pre : u.mem = s.mem)
    (tail : t.mem = fin.mem) :
    ∃ alt ∈ r.alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ fin.regs = u.regs ∧
      Stored s t pa n (fun j => v.extractLsb' (8 * j) 8) (descOf alt) := by
  obtain ⟨alt, mem, pa, a, g, p, ok, regs, inside, outside⟩ := storePost_physFrame post
  refine ⟨alt, mem, pa, a, g, p, ok, regs, fun j hj => ?_, fun q out nd => ?_⟩
  · rw [tail]
    exact inside j hj
  · rw [tail, ← pre]
    exact outside q out fun lu eq range => nd ⟨lu, eq, range⟩

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s t : State} {pa n : Nat}
  {byte : Nat → BitVec 8} {desc : Nat → Prop}

/-- A changed byte that some low address translates to is one of the stored bytes. -/
theorem Stored.changed (h : Stored s t pa n byte desc)
    (clean : ∀ (w : VA) a, w.getLsbD 55 = false → translated s w a → ¬ desc a)
    {w : VA} {a : Nat} (lo : w.getLsbD 55 = false) (tr : translated s w a)
    (diff : s.mem.get? a ≠ t.mem.get? a) : ∃ j < n, a = pa + j := by
  by_cases range : pa ≤ a ∧ a < pa + n
  · exact ⟨a - pa, by omega, by omega⟩
  · exact (diff (h.outside a range (clean w a lo tr)).symm).elim

/-- The local memory obligations of an attempt that stored `byte` at `pa`. -/
theorem Stored.effect (h : Stored s t pa n byte desc) (access : Access P l s)
    (frame : ReadFrame s t)
    (clean : ∀ (w : VA) a, w.getLsbD 55 = false → translated s w a → ¬ desc a)
    (target : ∀ j < n, ∃ v, TagClosed P v ∧ IsaWitness.Std.Leak.el0WritePA? s v = some (pa + j))
    (ref : ∀ v j, j < n → TagClosed P v → translated s v (pa + j) →
      content k p.post v = some (byte j))
    (low : ∀ v a, TagClosed P v → translated s v a → v.getLsbD 55 = false)
    (visible : ∀ v a, TagClosed P v → el0ReadPA? s v = some a → s.mem.get? a ≠ t.mem.get? a →
      content l t v = t.mem.get? a)
    (high : ∀ v : VA, TagClosed P v → v.getLsbD 55 = true → userMem s v = userMem t v) :
    Effect P k p l s t where
  access := access
  frame := frame
  writes := by
    intro w a lo tr diff
    obtain ⟨j, hj, rfl⟩ := h.changed clean lo tr diff
    exact target j hj
  value := by
    intro v a hv tr diff
    obtain ⟨j, hj, rfl⟩ := h.changed clean (low v a hv tr) tr diff
    rw [h.inside j hj]
    exact (ref v j hj hv tr).symm
  visible := visible
  high := high

end CertiFFI.Card.Interrupt
end
