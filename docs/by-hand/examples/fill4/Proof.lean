/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.fill4
import OpenDoor.fill4.Paths
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Entry.CallSafety.SimdReturn
import CertiFFI.Card.Entry.CallSafety.VectorLoop
import CertiFFI.Card.Entry.CallSafety.WorksVectorEnd
import CertiFFI.Card.Entry.CallSafety.WorksWrite

/-! A loop that writes 16 bytes in each round. `Facts s n k x`: what is true at the head of the loop after `k` rounds. `VectorLoop.lean` turns one round
into the whole loop. -/
noncomputable section
namespace OpenDoor.fill4
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitL1 (onGpr rd64G)
open Claim.Memory Claim.Memory.WriteGen Steps.fill4 SimdRecord
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev Word := BitVec (4 * 8)
/-- x0 points to 4 * x1 numbers of 32 bits. The function only writes them. -/
abbrev array : ArrayArg := ⟨4, .reg 0, .sum 0 [(4, 1)], .fill⟩
/-- Afterwards each of them is 1. -/
def value : State → Ins [] → Rows [array] → Answer.void.Value × Outs [] × Results [array] :=
  fun _ _ ys => ((), (), (ys.1.map fun _ => 1, ()))
abbrev count (s : State) := s.regs.gpr[1].toNat
def cost (n : Nat) := (if n = 0 then 1 else 4 + n * 3) + 1

abbrev ptr (s : State) := s.regs.gpr[0]
/-- The address that round `k` writes to. -/
abbrev loc (s : State) (k : Nat) := ptr s + BitVec.ofNat 64 (16 * k)
abbrev all (s : State) (n : Nat) : List Area := [⟨true, below s 0, 0⟩, ⟨true, ptr s, 4 * n⟩]
abbrev start (s : State) : Simd.Snap := ⟨⟨s.regs.gpr, s.regs.SP_EL0, none, Claim.memory s⟩, Simd.bank s⟩
/-- The constant that `movi v0.4s, #1` puts into q0. -/
abbrev ones := 0x1000000010000000100000001#128

/-- The memory after `k` rounds: `4 * k` numbers are 1, and nothing outside the array is changed. -/
structure Filled (s : State) (n k : Nat) (V : Bytes) : Prop where
  done : ∀ i < 4 * k, Versions.wordView V (ptr s + BitVec.ofNat 64 (4 * i)) 4 (1 : Word)
  rest : OthersUnchanged s (all s n) V

structure Facts (s : State) (n k : Nat) (x : Simd.Snap) : Prop where
  cur : x.core.g[0] = loc s k
  limit : x.core.g[1] = loc s (count s)
  kept : Claim.Kept 2 s x.core.g
  sp : x.core.sp = s.regs.SP_EL0
  constant : Simd.read x.v 0 = ones
  frame : Simd.Frame (Simd.bank s) x.v
  mem : Filled s n k x.core.V

def AtHead (s : State) (n k : Nat) (u : State) : Prop := ∃ x, Simd.atSnap s x u ∧ Facts s n k x
def Done (s : State) (n : Nat) (u : State) : Prop :=
  ∃ x, Simd.atSnap s x u ∧ Claim.Kept 2 s x.core.g ∧ x.core.sp = s.regs.SP_EL0 ∧ Simd.Frame (Simd.bank s) x.v ∧
    Filled s n (count s) x.core.V

variable {s : State} {E : Env} {xs : List Word} {k : Nat} {x : Simd.Snap}

/-! ## Addresses -/
theorem len (g : ArrayGiven array E s xs) : 4 * count s = xs.length := by
  have h : 0 + 4 * count s = xs.length := g.count
  rwa [Nat.zero_add] at h
theorem low (g : ArrayGiven array E s xs) : (ptr s).toNat + 4 * xs.length ≤ 2^55 := g.low
theorem fit (g : ArrayGiven array E s xs) (hk : k < count s) : 16 * k + 16 ≤ 4 * xs.length := by have := len g; omega

theorem span (g : ArrayGiven array E s xs) (hk : k < count s) : SpanAt (InAreas (all s xs.length)) (loc s k) 16 1 := by
  have a := low g
  have b := fit g hk
  refine ⟨?_, Nat.mod_one _, fun j hj => ⟨_, List.Mem.tail _ (List.Mem.head _), 16 * k + j, ?_, ?_⟩⟩
  · simp only [loc, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · show 16 * k + j < 4 * xs.length; omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem perm (g : ArrayGiven array E s xs) (hk : k < count s) : WriteNormalOK E s (loc s k) 16 :=
  ((g.write (by decide)).sub (16 * k) 16 (fit g hk)).writeNormalOK

theorem move (s : State) (k : Nat) : loc s k + 16#64 = loc s (k + 1) := by
  unfold loc
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

/-- Before the last round the two pointers differ: no address wraps, because the array ends below 2^55. -/
theorem unequal (g : ArrayGiven array E s xs) (hk : k < count s) : loc s k ≠ loc s (count s) := by
  have := len g
  have := low g
  intro eq
  have e := congrArg BitVec.toNat eq
  simp only [loc, BitVec.toNat_add, BitVec.toNat_ofNat] at e
  omega

/-! ## One round -/
theorem oneLane : ∀ i < 4, ones.extractLsb' (i * 32) 32 = 1 := by decide +kernel

theorem Filled.next {V U : Bytes} (h : Filled s xs.length k V) (g : ArrayGiven array E s xs) (hk : k < count s)
    (eff : Versions.Effect V U (loc s k) 16) (new : Versions.wordView U (loc s k) 16 ones) : Filled s xs.length (k + 1) U := by
  have b := fit g hk
  have a := low g
  refine ⟨fun i hi => ?_, h.rest.store (a := ⟨true, ptr s, 4 * xs.length⟩) (List.Mem.tail _ (List.Mem.head _)) rfl b eff⟩
  by_cases early : i < 4 * k
  · exact (h.done i early).carry (eff.keep (apart_within (ptr s) b (by omega) (by omega) (by omega)))
  let j := i - 4 * k
  have hj : j < 4 := by unfold j; omega
  have v := new.lane (4 * j) 4 (by omega)
  unfold loc at v
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * k + 4 * j = 4 * i by unfold j; omega, show 8 * (4 * j) = j * 32 by omega, oneLane j hj] at v
  exact v

/-- `str q0, [x0], #16` -/
abbrev afterStore (x : Simd.Snap) :=
  Simd.withBase (Simd.withStore x .quad 0 (Simd.address x 0)) true 0 (Simd.address x 0 + 16#64)

theorem stored (g : ArrayGiven array E s xs) (hk : k < count s) (h : Facts s xs.length k x) : Facts s xs.length (k + 1) (afterStore x) := by
  have data : Simd.storeValue x .quad 0 = ones := by
    change (Simd.read x.v 0).extractLsb' 0 128 = _
    rw [h.constant]; decide +kernel
  have a : Simd.address x 0 = loc s k := h.cur
  refine ⟨?_, ?_, ?_, h.sp, h.constant, h.frame, ?_⟩
  · change (x.core.g.setIfInBounds 0 (Simd.address x 0 + 16#64))[0] = _
    simp only [Vector.getElem_setIfInBounds_self, a, move]
  · change (x.core.g.setIfInBounds 0 _)[1] = _
    simpa using h.limit
  · intro j hj hi
    change (x.core.g.setIfInBounds 0 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact h.kept j hj hi
  · change Filled _ _ _ (Simd.withStore x .quad 0 (Simd.address x 0)).core.V
    rw [a]
    exact h.mem.next g hk (Versions.Effect.ofWord _ _ 16 _) (stored_view _ _ 16 data (by decide))

/-- `cmp x0, x1` -/
abbrev cmp (t : StateSnap) : StateSnap :=
  let p := AddSubShift.result true true ⟨1, 0, 1, 0, 0, 31⟩ (onGpr t.g)
  ⟨t.g.setIfInBounds 31 p.1, t.sp, some p.2, t.V⟩

theorem branch (h : Facts s xs.length k x) :
    ∃ fl, (cmp x.core).fl = some fl ∧ condHolds 1 fl = decide (loc s k ≠ loc s (count s)) := by
  refine ⟨_, rfl, ?_⟩
  change condHolds 1#4 (FlagValue.arithmetic true (rd64G 0 x.core.g) (rd64G 1 x.core.g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 x.core.g 0 (by decide), WordResult.read64 x.core.g 1 (by decide), CompareValue.sub_ne (.inr rfl)]
  change decide (x.core.g[0] ≠ x.core.g[1]) = _
  rw [h.cur, h.limit]

theorem compared (h : Facts s xs.length k x) : Facts s xs.length k ⟨cmp x.core, x.v⟩ := by
  have e : (cmp x.core).g = x.core.g := by
    change x.core.g.setIfInBounds 31 _ = _
    ext j hj; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  refine ⟨?_, ?_, ?_, h.sp, h.constant, h.frame, h.mem⟩
  · exact (congrArg (fun v => v[0]) e).trans h.cur
  · exact (congrArg (fun v => v[1]) e).trans h.limit
  · change Claim.Kept 2 s (cmp x.core).g
    rw [e]; exact h.kept

/-! ## Before the loop -/
theorem zeroTest (s : State) : cbzIsZero 1#1 1 s.regs.gpr = decide (count s = 0) := by
  rw [CompareValue.cbzX _ 1 (by decide) (v := s.regs.gpr[1]) rfl, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  rfl

theorem fresh (s : State) (n : Nat) : Filled s n 0 (Claim.memory s) :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), OthersUnchanged.start _ _⟩

/-- After `movi` and `add x1, x0, x1, lsl #4`. -/
abbrev init (s : State) : Simd.Snap :=
  ⟨⟨s.regs.gpr.setIfInBounds 1 (AddSubShift.result false false ⟨1, 0, 1, 4, 0, 1⟩ (onGpr s.regs.gpr)).1, s.regs.SP_EL0, none, Claim.memory s⟩,
    (Simd.withLoad (start s) 0 ones).v⟩

theorem initialized (s : State) (n : Nat) : Facts s n 0 (init s) := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, fresh s n⟩
  · change (s.regs.gpr.setIfInBounds 1 _)[0] = _
    simp [loc, ptr]
  · change (s.regs.gpr.setIfInBounds 1 _)[1] = _
    rw [Scalar.addLslX _ 1 0 1 4 (by decide) (by decide)]
    simp only [Vector.getElem_setIfInBounds_self]
    change ptr s + (s.regs.gpr[1] <<< (4 : Nat)) = ptr s + BitVec.ofNat 64 (16 * count s)
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]
  · intro j hj hi
    change (s.regs.gpr.setIfInBounds 1 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  · change Simd.read (Simd.put _ 0 (ones.zeroExtend 128)) 0 = _
    rw [Simd.read_put]
    rfl
  · exact (Simd.Frame.refl _).put 0 _ (fun a => absurd a (by decide))

/-! ## The whole function -/
section
variable {plan : AccessPlan} (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (g : ArrayGiven array E s xs)
include l good det g

theorem write (hk : k < count s) (h : Facts s xs.length k x) :
    Contract plan E (InAreas (all s xs.length)) 1 (site image 4) (site image 5) (Simd.atSnap s x) (Simd.atSnap s (afterStore x)) := by
  have a : Simd.address x 0 = loc s k := h.cur
  exact vector4.step l good det s _ x (by rw [a]; exact span g hk) (by rw [a]; exact perm g hk)

/-- Three instructions for each round, and one or four before them. `counted` asks for the four ways: no round at all, into the loop, from
round to round, and out of the last one. -/
theorem loop : Contract plan E (InAreas (all s xs.length)) (if count s = 0 then 1 else 4 + count s * 3)
    (site image 0) (site image 7) (Simd.atSnap s (start s)) (Done s xs.length) := by
  refine Contract.counted (h := site image 4) (AtHead s xs.length) (count s) 3 ?_ ?_ ?_ ?_
  · intro none u here pre
    obtain ⟨v, log, ret, snap⟩ := Contract.lift l keeps (fun _ l => path0.body (img := image) l good det s (InAreas (all s xs.length))
      (initial s) ((zeroTest s).trans (decide_eq_true none))) (Simd.bank s) u here pre
    exact ⟨v, log, ret, _, snap, (fun _ _ _ => rfl), rfl, Simd.Frame.refl _, by rw [none]; exact fresh s _⟩
  · intro some u here pre
    have a := Contract.lift l keeps (fun _ l => path1.body (img := image) l good det s (InAreas (all s xs.length))
      (initial s) ((zeroTest s).trans (decide_eq_false (by omega)))) (Simd.bank s)
    have b := vector1.step (img := image) l good det s (InAreas (all s xs.length)) (start s)
    have c := Contract.lift l keeps (fun _ l => path2.body (img := image) l good det s (InAreas (all s xs.length)) (initial s)) (init s).v
    obtain ⟨v, log, head, snap⟩ := ((a.seq b).seq c) u here pre
    exact ⟨v, log, head, init s, snap, initialized s _⟩
  · intro k hk u here ⟨x, snap, h⟩
    have after := stored g (by omega) h
    obtain ⟨fl, eq, test⟩ := branch after
    have go := Contract.lift l keeps (fun _ l => path3.body (img := image) l good det s (InAreas (all s xs.length))
      (afterStore x).core ⟨fl, eq, test.trans (decide_eq_true (unequal g hk))⟩) (afterStore x).v
    obtain ⟨v, log, head, out⟩ := ((write l good det g (by omega) h).seq go) u here snap
    exact ⟨v, log, head, _, out, compared after⟩
  · intro k hk u here ⟨x, snap, h⟩
    have after := stored g (by omega) h
    obtain ⟨fl, eq, test⟩ := branch after
    have go := Contract.lift l keeps (fun _ l => path4.body (img := image) l good det s (InAreas (all s xs.length))
      (afterStore x).core ⟨fl, eq, test.trans (decide_eq_false (by rw [hk]; simp))⟩) (afterStore x).v
    obtain ⟨v, log, ret, out⟩ := ((write l good det g (by omega) h).seq go) u here snap
    have z := compared after
    exact ⟨v, log, ret, _, out, z.kept, z.sp, z.frame, by rw [← hk]; exact z.mem⟩
end

theorem written (g : ArrayGiven array E s xs) {V : Bytes} (h : Filled s xs.length (count s) V) :
    StoreLoop.Words V (ptr s) 4 (xs.map fun _ => (1 : Word)) := by
  intro i hi
  rw [List.length_map] at hi
  simpa only [List.getElem?_eq_getElem (show i < (xs.map fun _ => (1 : Word)).length by simpa using hi), List.getElem_map, Option.getD_some]
    using h.done i (by rw [len g]; exact hi)

theorem result : WorksVector code [] [] [array] [] [] false 2 .void [] (fun _ _ _ => True) (fun _ _ _ => 0)
    (some fun s _ _ => cost (count s)) value := by
  intro plan E s l good det enter _ _ _ ys supply _ n areas _ _ enabled lo lr
  have placed : Loaded image plan E := l
  have g : ArrayGiven array E s ys.1 := supply.1
  obtain ⟨u, log, ret, y, snap, kept, sp, frame, mem⟩ := loop placed good det g s enter ⟨startSnap s, rfl, enabled⟩
  obtain ⟨t, log', stop, frame', still, regs, V, last, kept', rest, words⟩ := SimdRecord.finish (i := 7)
    (Q := fun t => ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Claim.Kept 2 s g ∧ OthersUnchanged s (all s ys.1.length) V ∧
      StoreLoop.Words V (ptr s) 4 (ys.1.map fun _ => (1 : Word)))
    placed good det (by decide +kernel) ret snap log lo lr (kept 30 (by decide) (by decide)) frame
    (fun t a => ⟨y.core.g, y.core.V, ⟨a.1, a.2.1, a.2.2.1.trans sp, trivial, a.2.2.2.2⟩, kept, mem.rest, written g mem⟩)
  exact ⟨cost (count s), t, fun _ h => Option.some.inj h, log', stop, frame', still, regs, V, last, kept', trivial,
    (fun _ h => nomatch h), rest, trivial, ⟨List.length_map _, words⟩, trivial⟩

theorem every_run : type_of% (Claim.Memory.WorksVector.always result) := Claim.Memory.WorksVector.always result

end OpenDoor.fill4
end

#print axioms OpenDoor.fill4.result
#print axioms OpenDoor.fill4.every_run
