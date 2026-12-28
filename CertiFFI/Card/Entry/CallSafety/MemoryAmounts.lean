/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryCallRows

/-! Lengths given by `Length.computed`: signed or 32-bit registers, signed fields, and factors.
These are rules for proofs of `Works`; the claim is `Works`. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open PathCall
variable {E : Env} {s v : State}

private theorem int_mul_toNat (v : Int) (k : Nat) : ((v + (0 : Nat)) / (1 : Nat) * (k : Nat)).toNat = k * v.toNat := by
  rw [Int.natCast_zero, Int.add_zero, Int.natCast_one, Int.ediv_one]
  cases v with
  | ofNat n =>
    change ((n : Int) * (k : Int)).toNat = k * n
    rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
  | negSucc n =>
    have h : Int.negSucc n * (k : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.natCast_nonneg k)
    have z1 : (Int.negSucc n * (k : Int)).toNat = 0 := Int.toNat_eq_zero.mpr h
    have z2 : (Int.negSucc n).toNat = 0 := rfl
    rw [z1, z2, Nat.mul_zero]

theorem arg_of_64 {r w : Nat} (hr : r < 31) (hw : w ≤ 64) {v : BitVec 64} (h : arg 64 s r = v) :
    arg w s r = v.setWidth w :=
  (arg_low s r hr hw).trans (congrArg (BitVec.setWidth w) ((arg_64 s r hr).symm.trans h))

/-- `k` times the unsigned low `bits` bits of x`r`. -/
theorem amount_reg_unsigned {r bits k : Nat} :
    (Amount.reg r bits false).length s 0 1 k = k * (arg bits s r).toNat := by
  simp only [Amount.length, Amount.value, Bool.false_eq_true, ite_false]
  simpa using int_mul_toNat ((arg bits s r).toNat : Int) k

/-- `k` times the signed low `bits` bits of x`r`, 0 if negative. -/
theorem amount_reg_signed {r bits k : Nat} :
    (Amount.reg r bits true).length s 0 1 k = k * (arg bits s r).toInt.toNat := by
  simp only [Amount.length, Amount.value, ite_true]
  exact int_mul_toNat (arg bits s r).toInt k

/-- `k` times a signed field of a struct that is there, 0 if negative. -/
theorem amount_stored_signed {b : Block} {x : Contents b.parts} {o z k : Nat} {d : BitVec (z * 8)}
    (given : BlockGiven b E s x) (field : Versions.wordView (memory s) (b.base s + BitVec.ofNat 64 o) z d) :
    (Amount.stored b.place o z true).length s 0 1 k = k * d.toInt.toNat := by
  have there : b.place.address s ≠ 0 := given.some
  simp only [Amount.length, Amount.value, ite_true]
  rw [ite_eq_right there]
  have e : number (memory s) (b.place.address s + BitVec.ofNat 64 o) z = d := number_of_view field
  rw [e]
  exact int_mul_toNat d.toInt k

/-- A field of a NULL struct gives length 0. -/
theorem amount_stored_none {p : Place} {o z k : Nat} {signed : Bool} (z0 : p.address s = 0) :
    (Amount.stored p o z signed).length s 0 1 k = 0 := by
  simp only [Amount.length, Amount.value]
  rw [ite_eq_left z0]
  cases signed <;> simp

theorem computed_reg_count {size r bits k : Nat} {place : Place} {use : Use} {xs : List (BitVec (size * 8))}
    (h : ArrayGiven ⟨size, place, .computed (.reg r bits false) 0 1 k, use⟩ E s xs) :
    xs.length = k * (arg bits s r).toNat :=
  h.count.symm.trans amount_reg_unsigned

theorem computed_reg_count_one {size r bits : Nat} {place : Place} {use : Use} {xs : List (BitVec (size * 8))}
    (h : ArrayGiven ⟨size, place, .computed (.reg r bits false) 0 1 1, use⟩ E s xs) :
    xs.length = (arg bits s r).toNat :=
  (computed_reg_count h).trans (Nat.one_mul _)

theorem computed_reg_signed_count {size r bits k : Nat} {place : Place} {use : Use} {xs : List (BitVec (size * 8))}
    (h : ArrayGiven ⟨size, place, .computed (.reg r bits true) 0 1 k, use⟩ E s xs) :
    xs.length = k * (arg bits s r).toInt.toNat :=
  h.count.symm.trans amount_reg_signed

theorem computed_reg_signed_count_one {size r bits : Nat} {place : Place} {use : Use} {xs : List (BitVec (size * 8))}
    (h : ArrayGiven ⟨size, place, .computed (.reg r bits true) 0 1 1, use⟩ E s xs) :
    xs.length = (arg bits s r).toInt.toNat :=
  (computed_reg_signed_count h).trans (Nat.one_mul _)

theorem computed_stored_signed_count {b : Block} {x : Contents b.parts} {size o z k : Nat} {place : Place} {use : Use}
    {xs : List (BitVec (size * 8))} {d : BitVec (z * 8)}
    (h : ArrayGiven ⟨size, place, .computed (.stored b.place o z true) 0 1 k, use⟩ E s xs)
    (given : BlockGiven b E s x) (field : Versions.wordView (memory s) (b.base s + BitVec.ofNat 64 o) z d) :
    xs.length = k * d.toInt.toNat :=
  h.count.symm.trans (amount_stored_signed given field)

theorem computed_stored_signed_count_one {b : Block} {x : Contents b.parts} {size o z : Nat} {place : Place} {use : Use}
    {xs : List (BitVec (size * 8))} {d : BitVec (z * 8)}
    (h : ArrayGiven ⟨size, place, .computed (.stored b.place o z true) 0 1 1, use⟩ E s xs)
    (given : BlockGiven b E s x) (field : Versions.wordView (memory s) (b.base s + BitVec.ofNat 64 o) z d) :
    xs.length = d.toInt.toNat :=
  (computed_stored_signed_count h given field).trans (Nat.one_mul _)

theorem computed_stored_none {size o z k : Nat} {p place : Place} {signed : Bool} {use : Use}
    {xs : List (BitVec (size * 8))}
    (h : ArrayGiven ⟨size, place, .computed (.stored p o z signed) 0 1 k, use⟩ E s xs) (z0 : p.address s = 0) :
    xs = [] :=
  List.eq_nil_of_length_eq_zero (h.count.symm.trans (amount_stored_none z0))

/-- Hand on a caller's array whole to a callee array with a `.computed` length. -/
theorem HandRows.whole_computed {target pc : BitVec 64} {out : StateSnap} {fs : List Code} {next : BitVec 64}
    {a : ArrayArg} {place : Place} {amt : Amount} {k : Nat} {use : Use} {zs ys : List (BitVec (a.size * 8))}
    (enter : Entry E target pc s out v) (g : ArrayGiven a E s zs) (row : ArrayHolds s a out.V zs.length ys)
    (mine : a.use = .read ∨ a.use = .update) (may : use ≠ .read → a.use ≠ .read) (start : place.address v = a.place.address s)
    (count : amt.length v 0 1 k = ys.length) :
    HandRows (only E fs next) v ⟨a.size, place, .computed amt 0 1 k, use⟩ ys (arrayObj s a zs.length ys) := by
  have low := g.low
  obtain ⟨grant, _⟩ := g.read mine
  obtain ⟨same, words⟩ := row
  constructor
  · refine ⟨count, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun writes => ?_⟩
    · show (place.address v).toNat + a.size * ys.length ≤ _
      rw [start, same]; exact low
    · show (place.address v).toNat % a.size = 0
      rw [start]; exact g.aligned
    · show Access.ReadGrant v (place.address v) (a.size * ys.length)
      rw [start, same]
      refine grantAt enter grant.toNormal fun j hj => ?_
      have pos : 0 < a.size := Nat.pos_of_ne_zero fun z => by
        have none : a.size * zs.length = 0 := Nat.mul_eq_zero.mpr (Or.inl z)
        omega
      have index : j / a.size < ys.length := by rw [same]; exact Nat.div_lt_of_lt_mul hj
      have byte := words.get index (j % a.size) (Nat.mod_lt _ pos)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at byte
      rw [byte]; rfl
    · show StoreLoop.Words (memory v) (place.address v) a.size ys
      rw [start]
      refine Joint.wordsCarry words fun j hj => enter.memoryAt (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)
      rw [same] at hj
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · show Access.WriteGrant _ v (place.address v) (a.size * ys.length)
      rw [start, same]
      exact writeGrantAt enter (g.write (may writes))
  · show Within ⟨use.writes, place.address v, a.size * ys.length⟩ ⟨a.use.writes, a.place.address s, a.size * zs.length⟩
    rw [start, same]
    refine ⟨fun wr => ?_, fun _ near => near⟩
    have wr : use.writes = true := wr
    have writes := may (by rintro rfl; exact absurd wr (by decide))
    show a.use.writes = true
    rcases mine with e | e
    · exact absurd e writes
    · rw [e]; rfl

theorem count_computed_reg_unsigned {target pc : BitVec 64} {out : StateSnap} {r bits fac n : Nat} {p : BitVec 64}
    (enter : Entry E target pc s out v) (small : r < 31) (ne : r ≠ 30) (hw : bits ≤ 64)
    (reg_ : out.g[r] = p) (len : fac * (BitVec.setWidth bits p).toNat = n) :
    (Amount.reg r bits false).length v 0 1 fac = n :=
  amount_reg_unsigned.trans ((congrArg (fun z : BitVec bits => fac * z.toNat) (handed_low enter small ne hw reg_)).trans len)

theorem count_computed_reg_signed {target pc : BitVec 64} {out : StateSnap} {r bits fac n : Nat} {p : BitVec 64}
    (enter : Entry E target pc s out v) (small : r < 31) (ne : r ≠ 30) (hw : bits ≤ 64)
    (reg_ : out.g[r] = p) (len : fac * (BitVec.setWidth bits p).toInt.toNat = n) :
    (Amount.reg r bits true).length v 0 1 fac = n :=
  amount_reg_signed.trans ((congrArg (fun z : BitVec bits => fac * z.toInt.toNat) (handed_low enter small ne hw reg_)).trans len)

theorem count_computed_reg64_unsigned {target pc : BitVec 64} {out : StateSnap} {r fac n : Nat} {p : BitVec 64}
    (enter : Entry E target pc s out v) (small : r < 31) (ne : r ≠ 30)
    (reg_ : out.g[r] = p) (len : fac * p.toNat = n) :
    (Amount.reg r 64 false).length v 0 1 fac = n :=
  amount_reg_unsigned.trans ((congrArg (fun z : BitVec 64 => fac * z.toNat) (handed_at enter small ne reg_)).trans len)

theorem count_computed_reg64_signed {target pc : BitVec 64} {out : StateSnap} {r fac n : Nat} {p : BitVec 64}
    (enter : Entry E target pc s out v) (small : r < 31) (ne : r ≠ 30)
    (reg_ : out.g[r] = p) (len : fac * p.toInt.toNat = n) :
    (Amount.reg r 64 true).length v 0 1 fac = n :=
  amount_reg_signed.trans ((congrArg (fun z : BitVec 64 => fac * z.toInt.toNat) (handed_at enter small ne reg_)).trans len)

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
