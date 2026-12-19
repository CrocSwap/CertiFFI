/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Abi.Defs.A64Refs

public section
namespace CertiFFI.Abi.A64Refs
set_option autoImplicit false

private theorem piece_mem {e b n i count pc w : Nat}
    (hi : i < count) (hp : pc = b + 4*i) (hw : w = (n >>> (32*i)) % 2^32)
    (hit : relevant e pc w = true) : (pc, w) ∈ piece e b n count := by
  induction count generalizing b n i with
  | zero => omega
  | succ count ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, Nat.shiftRight_zero] at hp hw
      subst pc w
      simp only [piece, hit, ↓reduceIte, List.mem_cons, true_or]
    | succ i =>
      have h := ih (b := b+4) (n := n >>> 32) (i := i) (by omega) (by omega)
        (by rw [← Nat.shiftRight_add, show 32 + 32*i = 32 * (i+1) by omega]; exact hw)
      rw [piece]
      split
      · exact List.mem_cons_of_mem _ h
      · exact h

private theorem page_mem {e b pc w p i n : Nat} {xs : List Nat}
    (hn : xs[p]? = some n) (hi : i < 8)
    (hp : pc = b + 32*p + 4*i) (hw : w = (n >>> (32*i)) % 2^32)
    (hit : relevant e pc w = true) : (pc, w) ∈ page e b xs := by
  induction xs generalizing b p with
  | nil => simp at hn
  | cons x xs ih =>
    rw [page, List.mem_append]
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst x
      exact Or.inl (piece_mem hi (by omega) hw hit)
    | succ p =>
      rw [List.getElem?_cons_succ] at hn
      exact Or.inr (ih hn (by omega))

/-- Every reference in the indexed segment is returned by the scan.
The lookup uses the 4096-byte chunks and 32-byte pieces of ProgramFacts. -/
theorem scan_mem {e b pc w c p i : Nat} {cs : List (List Nat)}
    (hi : i < 8) (hp : pc = b + 4096*c + 32*p + 4*i)
    (hw : w = ((cs.getD c []).getD p 0 >>> (32*i)) % 2^32)
    (hit : relevant e pc w = true) : (pc, w) ∈ scan e b cs := by
  simp only [List.getD_eq_getElem?_getD] at hw
  cases hc : cs[c]? with
  | none =>
    simp [hc] at hw
    subst w
    cases hit
  | some xs =>
    rw [hc, Option.getD_some] at hw
    cases hn : xs[p]? with
    | none =>
      simp [hn] at hw
      subst w
      cases hit
    | some n =>
      rw [hn, Option.getD_some] at hw
      induction cs generalizing b c with
      | nil => simp at hc
      | cons x cs ih =>
        rw [scan, List.mem_append]
        cases c with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
          subst x
          exact Or.inl (page_mem hn hi (by omega) hw hit)
        | succ c =>
          rw [List.getElem?_cons_succ] at hc
          exact Or.inr (ih (by omega) hc)

private theorem group_mask {w mask val : Nat} (h : w &&& mask == val)
    (a : mask &&& 0x1c000000 = 0x1c000000)
    (b : val &&& 0x1c000000 = (5 <<< 26)) :
    w &&& 0x1c000000 = (5 <<< 26) := by
  have e := congrArg (fun x => x &&& 0x1c000000) (eq_of_beq h)
  simpa only [Nat.and_assoc, a, b] using e

theorem direct_relevant {e pc w : Nat} (h : direct e pc w = true) :
    relevant e pc w = true := by
  have grp : w &&& 0x1c000000 = (5 <<< 26) := by
    unfold direct at h
    split at h
    · exact group_mask (by assumption : (w &&& 0x7c000000 == (5 <<< 26)) = true) rfl rfl
    split at h
    · rename_i test
      rcases Bool.or_eq_true_iff.mp test with a | a <;> exact group_mask a rfl rfl
    · exact group_mask (Bool.and_eq_true_iff.mp h).1 rfl rfl
  simp only [relevant, grp, beq_self_eq_true, ↓reduceIte, h]

/-- The second dispatch group includes both ADR and ADRP. -/
theorem adr_relevant {e pc w : Nat} (grp : w &&& 0x1f000000 = 0x10000000)
    (hit : (if w >>> 31 == 1 then pageRef e pc w
            else points e pc (adrImm w) 0x100000 1) = true) :
    relevant e pc w = true := by
  have g := congrArg (fun x => x &&& 0x1c000000) grp
  change w &&& 0x1f000000 &&& 0x1c000000 = 0x10000000 at g
  rw [Nat.and_assoc] at g
  change w &&& 0x1c000000 = 0x10000000 at g
  simp only [relevant, g, grp, hit, beq_self_eq_true, ↓reduceIte]
  simp

theorem literal_relevant {e pc w : Nat} (grp : w &&& 0x3b000000 = 0x18000000)
    (hit : points e pc (w >>> 5) 0x40000 4 = true) : relevant e pc w = true := by
  have g : w &&& 0x18000000 = 0x18000000 := by
    have t := congrArg (fun x => x &&& 0x18000000) grp
    rw [Nat.and_assoc] at t
    exact t
  have a : w &&& 0x1c000000 ≠ (5 <<< 26) := by
    intro h
    have t := congrArg (fun x => x &&& 0x18000000) h
    rw [Nat.and_assoc] at t
    exact absurd (g.symm.trans t) (by decide)
  have b : w &&& 0x1f000000 ≠ 0x10000000 := by
    intro h
    have t := congrArg (fun x => x &&& 0x18000000) h
    rw [Nat.and_assoc] at t
    exact absurd (g.symm.trans t) (by decide)
  simp at a
  simp [relevant, a, b, grp, hit]
end CertiFFI.Abi.A64Refs
