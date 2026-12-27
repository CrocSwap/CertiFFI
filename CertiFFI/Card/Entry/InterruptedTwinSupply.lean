/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinUse
public import CertiFFI.Card.Entry.CallSafety.StructClaim
public import CertiFFI.Card.Entry.CallSafety.Works
public import CertiFFI.Card.Entry.CallSafety.WorksRules

/-! What a claim asks about the caller's data, from the contents that Linux keeps for a start with absent pages.
A claim is used at a state `t` with all declared pages present. Each theorem here gives one of its conditions at `t`:
arrays, tables, structs, memory that is written, and the stack. `Interrupt.content kernel s` is the memory of the real
start `s`: the byte in memory, or the one that Linux keeps.
The first use of these steps, for a read-only array and a stack frame, is by isc-entry-b4f1 (review of D4293). -/
open IsaWitness.Release.Export.KitMem (InFoot Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.RetryPlan
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Rules.Release.Export KitMem
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false
variable {s t : State} {k : LinuxK} {P : VA → Prop} {r : Launch} {E : Env} {pc b : VA} {n : Nat}

/-- `n` bytes from `b` on are declared and lie below 2^55. -/
structure Declared (P : VA → Prop) (b : VA) (n : Nat) : Prop where
  low : b.toNat + n ≤ 2 ^ 55
  all : ∀ j < n, TagClosed P (b + BitVec.ofNat 64 j)

/-- Declared memory that the program may also write: Linux allows it, and the processor does not refuse it because the
page is executable (WXN). The function's environment lists it as written. -/
structure Writable (E : Env) (P : VA → Prop) (k : LinuxK) (s : State) (b : VA) (n : Nat) : Prop extends Declared P b n where
  permit : ∀ j < n, space.Allows k (b + BitVec.ofNat 64 j) .write
  wx : ∀ j < n, ∀ c, cfgAt s (b + BitVec.ofNat 64 j) = some c → c.wxn = true →
    ¬ space.Allows k (b + BitVec.ofNat 64 j) .exec
  inside : ∀ q, InFoot b n q → TagClosed E.writes q

private theorem step (b : VA) (i j : Nat) : b + BitVec.ofNat 64 i + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem Declared.slice (h : Declared P b n) {i m : Nat} (fit : i + m ≤ n) : Declared P (b + BitVec.ofNat 64 i) m := by
  have low := h.low
  refine ⟨?_, fun j lt => ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [step]; exact h.all _ (by omega)

theorem Declared.ofBytes (low : b.toNat + n ≤ 2 ^ 55) (h : Interrupted.DataIn (bytes b n) P) : Declared P b n :=
  ⟨low, fun j lt => ⟨_, h _ ⟨j, lt, rfl⟩, rfl⟩⟩

/-- On declared memory the full start holds what the real start holds. -/
theorem Ready.sameOn (h : Ready P k s t) (d : Declared P b n) :
    Versions.SameOn (Interrupt.content k s) (memory t) b n := by
  intro j lt
  refine h.memory_eq (d.all j lt) ?_
  have low := d.low
  unfold Untagged
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable (h : Ready P k s t) (start : At E pc t) (same : Interrupted.Twin r P k t s)
include h start same

theorem Ready.canRead (d : Declared P b n) : Access.ReadGrant t b n := h.readGrant start same d.low d.all

theorem Ready.canWrite (w : Writable E P k s b n) : Access.WriteGrant E t b n :=
  h.writeGrant start same w.low w.all w.permit w.wx w.inside

/-- One element of an array or a table. -/
theorem Ready.readOK (d : Declared P b n) {x : BitVec (n * 8)} (val : Versions.wordView (Interrupt.content k s) b n x) :
    ReadOK t (memory t) b n x :=
  ⟨val.carry (h.sameOn d), (h.canRead start same d).normal, d.low⟩

/-- One store of `n` bytes. -/
theorem Ready.writeOK (w : Writable E P k s b n) : WriteNormalOK E t b n := by
  have g := h.canWrite start same w
  exact ⟨⟨StoreAccess.ofBytes (by have := w.low; omega) g.byte, w.inside⟩, g.normal⟩

/-- The stack frame below the stack pointer. -/
theorem Ready.budget (w : Writable E P k s b n) (aligned : b.toNat % 16 = 0) : ByteBudget E t b n := by
  have g := h.canWrite start same w
  have low := w.low
  have fine (i : Nat) (fit : 16 * i ≤ n) : (b + BitVec.ofNat 64 (16 * i)).toNat % 16 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have bot : Mem.Store.isAligned b 16 = true := by unfold Mem.Store.isAligned; simpa using aligned
  refine ⟨⟨bot, fun i fit => ?_, g.normal, fun i fit => ?_, low, w.inside⟩, g.byte⟩
  · have e : ArmFull.Functions.Align_bits (b + BitVec.ofNat 64 (16 * i)) 16 = b + BitVec.ofNat 64 (16 * i) := by
      apply BitVec.eq_of_toNat_eq
      have low := Mem.Store.alignBits16_toNat (b + BitVec.ofNat 64 (16 * i))
      have := fine i fit
      omega
    rw [e]; simp
  refine StoreAccess.ofBytes ?_ fun j lt => ?_
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [step]; exact g.byte _ (by omega)

/-- A read-only array. -/
theorem Ready.elements {size ptr bound : Nat} {ends : Bool} {xs : List (BitVec (size * 8))}
    (d : Declared P (arg 64 s ptr) (size * xs.length))
    (count : match ends with
      | true => arg 64 s bound = arg 64 s ptr + BitVec.ofNat 64 (size * xs.length)
      | false => (arg 64 s bound).toNat = xs.length)
    (aligned : (arg 64 s ptr).toNat % size = 0)
    (val : ∀ i (hi : i < xs.length),
      Versions.wordView (Interrupt.content k s) (arg 64 s ptr + BitVec.ofNat 64 (size * i)) size xs[i]) :
    Elements size ptr ends bound t xs := by
  have ra : ∀ q, arg 64 t q = arg 64 s q := fun q => by unfold arg; rw [h.regs]
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · cases ends <;> simpa only [ra] using count
  · rw [ra]; exact d.low
  · rw [ra]; exact aligned
  · rw [ra]
    exact h.readOK start same (d.slice (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)) (val i hi)

omit start same in
/-- The elements of an array that is read or updated. -/
theorem Ready.words {size : Nat} {xs : List (BitVec (size * 8))} (d : Declared P b (size * xs.length))
    (val : StoreLoop.Words (Interrupt.content k s) b size xs) : StoreLoop.Words (memory t) b size xs := by
  intro i hi
  exact (val i hi).carry ((h.sameOn d).slice _ _ (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi))

end CertiFFI.Card.Entry.CallSafety.Claim
end
