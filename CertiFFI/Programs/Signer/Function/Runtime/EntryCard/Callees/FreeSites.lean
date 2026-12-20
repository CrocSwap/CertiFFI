/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeObj

/-! D2712. The direct free's per-site facts: the operand registers at each step, the bytes each
load reads, and the callee-saved registers at the return. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.FreeSite
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable (e : FreeObj.Ent)

theorem x0At0 : (e.gAt 0)[0] = e.a := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x9At1 : (e.gAt 1)[9] = e.hi.setWidth 64 := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x8At2 : (e.gAt 2)[8] = (e.hi >>> 24).setWidth 64 := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x8At4 : (e.gAt 4)[8] = (e.hi >>> 24).setWidth 64 := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x8At6 : (e.gAt 6)[8] = (e.hi >>> 24).setWidth 64 := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x0At10 : (e.gAt 10)[0] = e.a := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x0At11 : (e.gAt 11)[0] = e.a := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x8At12 : (e.gAt 12)[8] = e.b + KitL1.pageOf FreeObj.mapSlot := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
  rfl
theorem x0At13 : (e.gAt 13)[0] = e.a := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x9At14 : (e.gAt 14)[9] = e.a >>> 26 := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x8At15 : (e.gAt 15)[8] = e.l1 := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x9At15 : (e.gAt 15)[9] = (e.a >>> 26) &&& 0x3ffffffff8#64 := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x8At16 : (e.gAt 16)[8] = e.l2 := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x10At16 : (e.gAt 16)[10] = (e.a >>> 16) &&& 0x1fff#64 := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x0At17 : (e.gAt 17)[0] = e.pg := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x0At18 : (e.gAt 18)[0] = e.pg := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x8At20 : (e.gAt 20)[8] = e.own := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x9At20 : (e.gAt 20)[9] = e.tls := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x0At22 : (e.gAt 22)[0] = e.pg := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x0At23 : (e.gAt 23)[0] = e.pg := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x1At24 : (e.gAt 24)[1] = e.a := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x0At24 : (e.gAt 24)[0] = e.pg := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x8At25 : (e.gAt 25)[8] = e.head := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x1At25 : (e.gAt 25)[1] = e.a := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x9At26 : (e.gAt 26)[9] = e.used.setWidth 64 := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x8At27 : (e.gAt 27)[8] = (e.used - 1#32).setWidth 64 := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x0At27 : (e.gAt 27)[0] = e.pg := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]
theorem x30At29 : (e.gAt 29)[30] = e.g0[30] := by
  simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]

/-- The callee-saved registers at the return are the entry's. -/
theorem saved (i : Nat) (h : i < 31) (hi : 19 ≤ i) : (e.gAt 30)[i] = e.g0[i] := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨
        i = 29 ∨ i = 30 := by omega
  all_goals simp (config := { decide := true }) only [FreeObj.Ent.gAt, FreeObj.Ent.stepG,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, ne_eq, not_false_eq_true]

variable {e}

/-- A load's bytes in a state whose untagged view is the trajectory view. -/
theorem load {R : VA → Option (BitVec 8)} {k n : Nat} {a : VA} {val : BitVec n}
    (view : ∀ q, KitMem.Untagged q → R q = e.viewAt k q) (rd : e.Reads k a val)
    (lo : a.toNat + n / 8 ≤ 2 ^ 55) :
    ∀ j < n / 8, R (a + BitVec.ofNat 64 j) = some (Push.Ent.le val j) := by
  intro j hj
  rw [view _ (by unfold KitMem.Untagged; bv_omega)]
  exact rd j hj

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.FreeSite
end
