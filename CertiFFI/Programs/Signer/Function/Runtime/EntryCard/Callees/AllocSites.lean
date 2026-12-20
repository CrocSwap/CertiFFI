/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocStart

/-! D2712. The warm allocation's per-site facts: the operand registers at each step, the bytes
each load reads, and the callee-saved registers at the return. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.AllocSite
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable (e : Alloc.Ent)

theorem x19At1 : (e.gAt 1)[19] = e.g0[19] := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x0At4 : (e.gAt 4)[0] = e.g0[0] := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x0At5 : (e.gAt 5)[0] = e.g0[0] := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x8At6 : (e.gAt 6)[8] = e.tls := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x1At7 : (e.gAt 7)[1] = e.req := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x8At8 : (e.gAt 8)[8] = e.tls := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x9At9 : (e.gAt 9)[9] = e.req + 7#64 := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x10At10 : (e.gAt 10)[10] = e.tls + 32#64 := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x8At11 : (e.gAt 11)[8] = e.heap := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x9At11 : (e.gAt 11)[9] = e.rs := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x11At12 : (e.gAt 12)[11] = e.cnt := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x9At13 : (e.gAt 13)[9] = e.heap + e.rs := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x10At14 : (e.gAt 14)[10] = e.tls + 32#64 := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x11At14 : (e.gAt 14)[11] = e.cnt + 1#64 := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x9At15 : (e.gAt 15)[9] = e.pg := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x0At16 : (e.gAt 16)[0] = e.blk := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x0At17 : (e.gAt 17)[0] = e.blk := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x9At18 : (e.gAt 18)[9] = e.pg := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x0At19 : (e.gAt 19)[0] = e.blk := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x8At20 : (e.gAt 20)[8] = e.nxt := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x9At20 : (e.gAt 20)[9] = e.pg := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x10At21 : (e.gAt 21)[10] = e.used.setWidth 64 := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x8At22 : (e.gAt 22)[8] = (e.used + 1#32).setWidth 64 := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x9At22 : (e.gAt 22)[9] = e.pg := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x19At23 : (e.gAt 23)[19] = e.req := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x0At23 : (e.gAt 23)[0] = e.blk := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x30At26 : (e.gAt 26)[30] = e.g0[30] := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]
theorem x0At27 : (e.gAt 27)[0] = e.blk := by
  simp [Alloc.Ent.gAt, Alloc.Ent.stepG]

/-- The callee-saved registers at the return are the entry's. -/
theorem saved (i : Nat) (h : i < 31) (hi : 19 ≤ i) : (e.gAt 27)[i] = e.g0[i] := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨
        i = 29 ∨ i = 30 := by omega
  all_goals simp [Alloc.Ent.gAt, Alloc.Ent.stepG]

variable {e}

/-- A load's bytes in a state whose untagged view is the trajectory view. -/
theorem load {R : VA → Option (BitVec 8)} {k n : Nat} {a : VA} {val : BitVec n}
    (view : ∀ q, KitMem.Untagged q → R q = e.viewAt k q) (rd : e.Reads k a val)
    (lo : a.toNat + n / 8 ≤ 2 ^ 55) :
    ∀ j < n / 8, R (a + BitVec.ofNat 64 j) = some (Push.Ent.le val j) := by
  intro j hj
  rw [view _ (by unfold KitMem.Untagged; bv_omega)]
  exact rd j hj

theorem le_low (hi lo : BitVec 64) {j : Nat} (hj : j < 8) :
    Push.Ent.le (hi ++ lo) j = Push.Ent.le lo j := by
  unfold Push.Ent.le
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have : 8 * j + i < 64 := by omega
  simp [this]

theorem le_high (hi lo : BitVec 64) {j : Nat} (hj : 8 ≤ j) :
    Push.Ent.le (hi ++ lo) j = Push.Ent.le hi (j - 8) := by
  unfold Push.Ent.le
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have : ¬ 8 * j + i < 64 := by omega
  simp only [this, ↓reduceIte]
  congr 2
  omega

/-- The thread pair as one 16-byte read: the counter below the heap. -/
theorem pair (ok : e.Ok) : e.Reads 10 (e.tls + 32#64) (e.heap ++ e.cnt) := by
  intro j hj
  by_cases lo : j < 8
  · rw [le_low _ _ lo]
    exact ok.cntR j lo
  · have hi : 8 ≤ j := by omega
    rw [le_high _ _ hi]
    have h := ok.heapR (j - 8) (by omega)
    have a : e.tls + 40#64 + BitVec.ofNat 64 (j - 8) = e.tls + 32#64 + BitVec.ofNat 64 j := by
      bv_omega
    rw [a] at h
    exact h

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.AllocSite
end
