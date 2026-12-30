/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Zeros.Statement
import CertiFFI.Card.Tests.JointClaim.Zeros.Loop
import CertiFFI.Card.Entry.CallSafety.StructRules
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
/-! zeros.c: what the claim gives (`StructsGiven` with buffers, the areas) in the words of the loops, and the theorem. NO assumption about another function. -/
noncomputable section
namespace CertiFFI.Card.Tests.Zeros
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Tests.Zeros (image initial)
open CertiFFI.Card.Tests.Zeros.Steps.zeros
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def ptrOf (p : StructRow pieces) : BitVec 64 := (show Vector (BitVec 64) 1 from p.fields.1)[0]
def lenOf (p : StructRow pieces) : BitVec 32 := (show Vector (BitVec 32) 1 from p.fields.2.1)[0]
def kindOf (p : StructRow pieces) : BitVec 32 := (show Vector (BitVec 32) 1 from p.fields.2.2.1)[0]
def item (p : StructRow pieces) : Item := ⟨ptrOf p, lenOf p, kindOf p, (p.buffers.headD none).getD []⟩
variable {E : Env} {s : State} {rows : List (StructRow pieces)}
theorem base_eq (s : State) : pieces.first.base s = s.regs.gpr[0] := arg_64 s 0 (by decide)
theorem at_eq (there : s.regs.gpr[0] ≠ 0#64) (i : Nat) : (pieces.at i).base s = s.regs.gpr[0] + BitVec.ofNat 64 (16 * i) := by
  rw [pieces.at_base s i (by rw [base_eq]; exact there), base_eq]
theorem there_of (g : StructsGiven pieces E s rows) {i : Nat} (h : i < rows.length) : s.regs.gpr[0] ≠ 0#64 := by
  intro z
  have b := (g.each i h).some
  have e : (pieces.at i).base s = 0 := by
    show (if pieces.first.place.address s = 0 then 0 else _) = _
    exact ite_eq_left ((base_eq s).trans z)
  exact b e
theorem fields_of (g : StructsGiven pieces E s rows) (i : Nat) (h : i < rows.length) :
    ReadOK s (memory s) (s.regs.gpr[0] + BitVec.ofNat 64 (16 * i + 0)) 8 (ptrOf rows[i]) ∧ ReadOK s (memory s) (s.regs.gpr[0] + BitVec.ofNat 64 (16 * i + 8)) 4 (lenOf rows[i]) ∧
      ReadOK s (memory s) (s.regs.gpr[0] + BitVec.ofNat 64 (16 * i + 12)) 4 (kindOf rows[i]) := by
  obtain ⟨grant, holds, _⟩ := (g.each i h).read (Or.inl rfl)
  rw [at_eq (there_of g h) i] at grant holds
  have r1 := (grant.sub 0 8 (show 0 + 8 ≤ 16 by decide)).readOK (V := memory s) (d := ptrOf rows[i]) (holds.1 0 (by decide))
  have r2 := (grant.sub 8 4 (show 8 + 4 ≤ 16 by decide)).readOK (V := memory s) (d := lenOf rows[i]) (holds.2.1 0 (by decide))
  have r3 := (grant.sub 12 4 (show 12 + 4 ≤ 16 by decide)).readOK (V := memory s) (d := kindOf rows[i]) (holds.2.2.1 0 (by decide))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at r1 r2 r3
  exact ⟨r1, r2, r3⟩
theorem number_at (g : StructsGiven pieces E s rows) (i : Nat) (h : i < rows.length) :
    number (memory s) ((pieces.at i).base s + BitVec.ofNat 64 0) 8 = ptrOf rows[i] ∧ number (memory s) ((pieces.at i).base s + BitVec.ofNat 64 8) 4 = lenOf rows[i] ∧
      number (memory s) ((pieces.at i).base s + BitVec.ofNat 64 12) 4 = kindOf rows[i] := by
  obtain ⟨a, b, c⟩ := fields_of g i h
  rw [at_eq (there_of g h) i]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨number_of_view a.bytes, number_of_view b.bytes, number_of_view c.bytes⟩
/-- The one buffer of piece `i`: there exactly if `kind` is 0. -/
theorem buffer_of (g : StructsGiven pieces E s rows) (i : Nat) (h : i < rows.length) :
    (kindOf rows[i] = 0#32 ∧ ∃ xs, rows[i].buffers = [some xs] ∧ ((xs = [] ∧ lenOf rows[i] = 0#32) ∨ ArrayGiven (pieces.buffer i ⟨0, (8, 4), some (12, 4, [(0, 0)])⟩) E s xs)) ∨
      (kindOf rows[i] ≠ 0#32 ∧ rows[i].buffers = [none]) := by
  obtain ⟨len, each⟩ := g.buffers i h
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp len
  have b := each 0 (by decide) (by rw [hx]; exact Nat.one_pos)
  simp only [hx, List.getElem_cons_zero] at b
  obtain ⟨_, nl, nk⟩ := number_at g i h
  have has : pieces.Has s i ⟨0, (8, 4), some (12, 4, [(0, 0)])⟩ ↔ kindOf rows[i] = 0#32 := by
    show Ranges.has [(0, 0)] (number (memory s) ((pieces.at i).base s + BitVec.ofNat 64 12) 4).toNat ↔ _
    rw [nk]
    constructor
    · rintro (h | ⟨r, h, _, le⟩)
      · exact absurd h (by simp)
      · obtain rfl : r = (0, 0) := by simpa using h
        exact BitVec.eq_of_toNat_eq (Nat.le_zero.mp le)
    · intro z; rw [z]; exact Or.inr ⟨(0, 0), by simp, Nat.le_refl _, Nat.le_refl _⟩
  cases x with
  | none => exact .inr ⟨fun z => b (has.mpr z), hx⟩
  | some xs =>
    refine .inl ⟨has.mp b.1, xs, hx, b.2.imp (fun z => ⟨z.1, ?_⟩) id⟩
    have e : (number (memory s) ((pieces.at i).base s + BitVec.ofNat 64 8) 4).toNat = 0 := z.2
    rw [nl] at e; exact BitVec.eq_of_toNat_eq e
theorem zeros_of (g : StructsGiven pieces E s rows) (i : Nat) (h : i < rows.length) : zerosOf rows[i] = (item rows[i]).zeros := by
  rcases buffer_of g i h with ⟨k, xs, hx, _⟩ | ⟨k, hx⟩
  · unfold zerosOf Item.zeros item; rw [hx]; exact (ite_eq_left k).symm
  · unfold zerosOf Item.zeros; rw [hx]; exact (ite_eq_right k).symm
theorem total_eq (g : StructsGiven pieces E s rows) : total rows = rest (rows.map item) 0 := by
  unfold total rest
  rw [List.drop_zero, List.map_map]
  congr 1
  refine List.map_congr_left fun p mem => ?_
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem mem
  exact zeros_of g i h

/-- The premises of the claim, in the words of the loops. -/
theorem given_of (g : StructsGiven pieces E s rows) (some_ : 0 < rows.length) {P : BitVec 64 → Prop}
    (scope : ∀ a ∈ Memory.structAreas s [pieces] (rows, ()) ++ (Memory.bufferAreas s [pieces] (rows, ()) ++ Memory.textAreas s [pieces] (rows, ())), ∀ q, bytes a.start a.size q → P q) :
    Given P s s.regs.gpr[0] (rows.map item) := by
  have low := g.low
  have al := g.aligned
  rw [base_eq] at low al
  have low : s.regs.gpr[0].toNat + 16 * (rows.length + 1) ≤ 2^55 := low
  have al : s.regs.gpr[0].toNat % 8 = 0 := al
  have span : ∀ i (_ : i < rows.length) (o z : Nat), o + z ≤ 16 → (z = 8 ∨ z = 4) → o % z = 0 → SpanAt P (s.regs.gpr[0] + BitVec.ofNat 64 (16 * i + o)) z z := by
    intro i h o z fit zs oz
    have sum : (s.regs.gpr[0] + BitVec.ofNat 64 (16 * i + o)).toNat = s.regs.gpr[0].toNat + (16 * i + o) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * i + o < 2^64), Nat.mod_eq_of_lt (by omega)]
    refine ⟨by rw [sum]; omega, by rw [sum]; rcases zs with rfl | rfl <;> omega, fun j hj => ?_⟩
    refine scope ⟨false, pieces.first.base s, 16 * rows.length⟩ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))) _ ⟨16 * i + o + j, by show _ < 16 * rows.length; omega, ?_⟩
    rw [base_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  have get : ∀ i (h : i < (rows.map item).length), (rows.map item)[i] = item (rows[i]'(by rwa [List.length_map] at h)) := fun i h => List.getElem_map ..
  have buf : ∀ i (h : i < rows.length), (item rows[i]).kind = 0#32 → (item rows[i]).buf.length = (item rows[i]).len.toNat ∧ ((item rows[i]).buf ≠ [] → (item rows[i]).ptr.toNat + (item rows[i]).buf.length ≤ 2^55) ∧
      ∀ j (hj : j < (item rows[i]).buf.length), SpanAt P ((item rows[i]).ptr + BitVec.ofNat 64 j) 1 1 ∧ ReadOK s (memory s) ((item rows[i]).ptr + BitVec.ofNat 64 j) 1 (item rows[i]).buf[j] := by
    intro i h kind
    rcases buffer_of g i h with ⟨_, xs, hx, given⟩ | ⟨no, _⟩
    · have b : (item rows[i]).buf = xs := by unfold item; rw [hx]; rfl
      rw [b]
      rcases given with ⟨rfl, zero⟩ | a
      · refine ⟨?_, fun no => absurd rfl no, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
        show 0 = (lenOf rows[i]).toNat
        rw [zero]; rfl
      obtain ⟨np, nl, _⟩ := number_at g i h
      have there : (pieces.at i).base s ≠ 0 := (g.each i h).some
      have pl : (pieces.buffer i ⟨0, (8, 4), some (12, 4, [(0, 0)])⟩).place.address s = ptrOf rows[i] := by
        show (if (pieces.at i).base s = 0 then 0 else number (memory s) ((pieces.at i).base s + BitVec.ofNat 64 0) 8) = _
        rw [ite_eq_right there, np]
      have c := a.count
      change (if (pieces.at i).base s = 0 then 0 else (number (memory s) ((pieces.at i).base s + BitVec.ofNat 64 8) 4).toNat) = xs.length at c
      rw [ite_eq_right there, nl] at c
      have far := a.low
      rw [pl] at far
      have far : (ptrOf rows[i]).toNat + 1 * xs.length ≤ 2^55 := far
      obtain ⟨grant, words⟩ := a.read (Or.inl rfl)
      rw [pl] at grant words
      refine ⟨c.symm, fun _ => by show (ptrOf rows[i]).toNat + _ ≤ _; omega, fun j hj => ⟨⟨?_, Nat.mod_one _, fun x hx1 => ?_⟩, ?_⟩⟩
      · show (ptrOf rows[i] + BitVec.ofNat 64 j).toNat + 1 ≤ 2^55
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega)]; omega
      · obtain ⟨y, ys, rfl⟩ : ∃ y ys, xs = y :: ys := by cases xs with | nil => exact absurd hj (Nat.not_lt_zero _) | cons y ys => exact ⟨y, ys, rfl⟩
        refine scope ⟨false, ptrOf rows[i], (y :: ys).length⟩ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨0, by simp, List.mem_filterMap.mpr ⟨i, List.mem_range.mpr h, ?_⟩⟩)))) _ ⟨j, hj, ?_⟩
        · rw [List.getElem?_eq_getElem h, Option.map_some, Option.getD_some, hx]
          show some (⟨false, (pieces.buffer i ⟨0, (8, 4), some (12, 4, [(0, 0)])⟩).place.address s, (y :: ys).length⟩ : Area) = _
          rw [pl]
        · obtain rfl : x = 0 := by omega
          rw [BitVec.add_zero]; rfl
      · have hj : j < xs.length := hj
        refine (grant.sub j 1 (by show j + 1 ≤ 1 * xs.length; omega)).readOK (V := memory s) (d := xs[j]) ?_
        have w := StoreLoop.Words.get words hj
        rwa [show (pieces.buffer i ⟨0, (8, 4), some (12, 4, [(0, 0)])⟩).size * j = j from Nat.one_mul j] at w
    · exact absurd kind no
  refine ⟨by rw [List.length_map]; exact low, fun i h => ?_, fun i h => ?_, fun i h => ?_, fun i h => ?_, fun i h => ?_, fun i h => ?_⟩
  all_goals
    have h' : i < rows.length := by rwa [List.length_map] at h
    simp only [get]
  · exact ⟨span i h' 0 8 (by decide) (.inl rfl) rfl, (fields_of g i h').1⟩
  · exact ⟨span i h' 8 4 (by decide) (.inr rfl) rfl, (fields_of g i h').2.1⟩
  · exact ⟨span i h' 12 4 (by decide) (.inr rfl) rfl, (fields_of g i h').2.2⟩
  · exact fun k => (buf i h' k).1
  · exact fun k => (buf i h' k).2.1
  · exact fun k => (buf i h' k).2.2

open CertiFFI.Card.Entry.CallSafety.Claim.Joint (WorksJoint exactly Header follows_none)
theorem works : WorksJoint header () 0 allowed (fun _ _ => 0) none (exactly value) := by
  refine ⟨by intro e he; simp at he, ?_⟩
  intro plan E s l good det start own h m hs pre
  obtain ⟨_, _, _, given, _⟩ := pre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨structs, _⟩, _⟩ := given
  have n : (arg 64 s 1).toNat = m.structs.1.length := Option.some.inj structs.count
  rw [arg_64 s 1 (by decide)] at n
  have low := structs.low
  have small : m.structs.1.length < 2^60 := by have : pieces.first.size = 16 := rfl; rw [this] at low; omega
  have scope : ∀ a ∈ Memory.structAreas s [pieces] (m.structs.1, ()) ++ (Memory.bufferAreas s [pieces] (m.structs.1, ()) ++ Memory.textAreas s [pieces] (m.structs.1, ())), ∀ q, bytes a.start a.size q → InAreas (header.allAreas 0 s h 0 m ++ header.errnoArea own) q :=
    fun a mem q in_ => ⟨a, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem)), in_⟩
  obtain ⟨i, k, u, out, moved, here, ret, snap, log, sp, mem, kept, x0⟩ := from_entry (P := InAreas (header.allAreas 0 s h 0 m ++ header.errnoArea own)) (es := m.structs.1.map item) l good det
    (by rw [List.length_map, ← n, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by rw [List.length_map]; exact small) (fun pos => given_of structs (by rwa [List.length_map] at pos) scope) s start (CertiFFI.Card.Tests.Zeros.startSnap s)
  refine Memory.ofRun l good det moved here ret snap log (fun j hj ge => kept j hj (by omega)) fun t end_ => ?_
  refine ⟨nofun, _, rfl, nofun, out.g, out.V, rfl, ⟨end_.1, end_.2.1, end_.2.2.1.trans sp, trivial, end_.2.2.2.2⟩, fun j hj ge ne => kept j hj (by have : 18 ≤ j := ge; omega), rfl, ?_, by simp, trivial, trivial, ?_, ?_⟩
  · show reg 64 out.g 0 = BitVec.ofNat 64 (total m.structs.1)
    rw [reg_low out.g 0 (by decide) (by decide), BitVec.extractLsb'_eq_self, total_eq structs]; exact x0
  · intro q far; rw [mem]
  · exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
#print axioms works
end CertiFFI.Card.Tests.Zeros
end
