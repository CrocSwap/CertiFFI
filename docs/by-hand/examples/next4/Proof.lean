/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OpenDoor.next4
public import OpenDoor.next4.Paths
public import IsaWitness.ModelIface.Core.Export.SailLib
public import CertiFFI.Card.Entry.CallSafety.SimdAdd
public import CertiFFI.Card.Entry.CallSafety.SimdReturn
public import CertiFFI.Card.Entry.CallSafety.WorksVectorEnd
public import CertiFFI.Card.Entry.CallSafety.WorksWrite

section
/-! What an ADD does to each number. The step in `Paths.lean` says that the register holds `addV`, one number of 128 bits. `addV_lane`: each of the
numbers in it is the sum of the two numbers at the same place, in their own width. `addV_high`: the forms of 64 bits set the upper half to 0. Nothing
here is special to `next4`, so you can copy this section for another function. -/
@[expose] public noncomputable section
namespace OpenDoor.Lanes
open IsaWitness.Forms.Impl.Forms VectorArithmetic VectorLogical
open IsaWitness.Forms.Impl.VectorLanes
open IsaWitness.Release.Export.TwoRunSimdSteps
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem endpoints (i b : Nat) (hb : 0 < b) :
    Sail.Int.toNatChecked (((i : Int) + 1) * b - 1) - Sail.Int.toNatChecked ((i : Int) * b) + 1 = b ∧
    Sail.Int.toNatChecked ((i : Int) * b) = i * b := by
  rw [Int.add_mul, Int.one_mul, ← Int.natCast_mul]
  generalize i * b = m
  have low : Sail.Int.toNatChecked (↑m) = m := by simp [Sail.Int.toNatChecked]
  have high : Sail.Int.toNatChecked (↑m + (b : Int) - 1) = m + b - 1 := by
    unfold Sail.Int.toNatChecked
    split <;> omega
  rw [high, low]
  exact ⟨by omega, rfl⟩

private theorem elem {w b : Nat} (x : BitVec w) (i : Nat) (hb : 0 < b) :
    element x i b = x.extractLsb' (i * b) b := by
  have ⟨hi, lo⟩ := endpoints i b hb
  unfold element Sail.BitVec.extractLsb BitVec.extractLsb
  simp only [Int.one_mul, Int.add_mul] at hi
  rw [hi, lo]
  simp [Sail.BitVec.castWidth]

private theorem put {w b : Nat} (x : BitVec w) (i : Nat) (y : BitVec b) (hb : 0 < b) :
    IsaWitness.Forms.Impl.VectorLanes.insert x i b y = Sail.BitVec.updateSubrange' x (i * b) b y := by
  have ⟨hi, lo⟩ := endpoints i b hb
  unfold IsaWitness.Forms.Impl.VectorLanes.insert Sail.BitVec.updateSubrange
  rw [hi, lo]
  simp [Sail.BitVec.castWidth]

private theorem putHere {w b : Nat} (x : BitVec w) (i : Nat) (y : BitVec b)
    (hb : 0 < b) (fit : i * b + b ≤ w) :
    (IsaWitness.Forms.Impl.VectorLanes.insert x i b y).extractLsb' (i * b) b = y := by
  rw [put _ _ _ hb]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [Sail.BitVec.updateSubrange', hj,
    show i * b + j < w by omega, show ¬ i * b + j < i * b by omega]

private theorem putLater {w b : Nat} (x : BitVec w) (i k : Nat) (y : BitVec b)
    (hb : 0 < b) (lt : i < k) (fit : i * b + b ≤ w) :
    (IsaWitness.Forms.Impl.VectorLanes.insert x k b y).extractLsb' (i * b) b = x.extractLsb' (i * b) b := by
  rw [put _ _ _ hb]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := Nat.mul_le_mul_right b lt
  rw [Nat.succ_mul] at h
  simp [Sail.BitVec.updateSubrange', hj,
    show i * b + j < w by omega, show i * b + j < k * b by omega]

private theorem unpack {w b : Nat} (d : Nat → BitVec b) (hb : 0 < b)
    (i n : Nat) (lt : i < n) (fit : i * b + b ≤ w) :
    ((List.range' 0 n).foldl (fun (x : BitVec w) k => IsaWitness.Forms.Impl.VectorLanes.insert x k b (d k)) 0).extractLsb' (i * b) b = d i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range'_1_concat, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
    · rw [putLater _ _ _ _ hb h fit, ih h]
    · exact putHere _ _ _ hb fit

private theorem dims {w : Nat} (g : Shape w) : 0 < g.bits ∧ g.lanes * g.bits = w := by
  cases g with
  | scalar => decide
  | @vector wide l => cases wide <;> cases l <;> decide

private theorem extendLane {w b : Nat} (x : BitVec w) (k : Nat) (fit : k + b ≤ w) (le : w ≤ 128) :
    (x.zeroExtend 128).extractLsb' k b = x.extractLsb' k b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [hj, show k + j < 128 by omega]

private theorem sliceLane {w b : Nat} (x : BitVec 128) (k : Nat) (fit : k + b ≤ w) :
    (x.extractLsb' 0 w).extractLsb' k b = x.extractLsb' k b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [hj, show k + j < w by omega]

/-- Each result lane is the sum in the lane's bit width, starting with lane zero at the low end. -/
theorem addV_lane (v : Bank) (f : AddVector.Fields) {g : Shape (width false (AddVector.wide f))}
    (ok : AddVector.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (addV v f).extractLsb' (i * g.bits) g.bits =
      (v f.rn.toFin).extractLsb' (i * g.bits) g.bits + (v f.rm.toFin).extractLsb' (i * g.bits) g.bits := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  have le : width false (AddVector.wide f) ≤ 128 := by
    cases AddVector.wide f <;> decide
  simp only [addV, ok, Shape.packed]
  rw [extendLane _ _ fit le, unpack _ hb i _ lt fit]
  have one (r : Fin 32) :
      element (sliceV v r (AddVector.wide f)) i g.bits = (v r).extractLsb' (i * g.bits) g.bits :=
    (elem _ _ hb).trans (sliceLane (v r) _ fit)
  exact congr (congrArg (fun a : BitVec g.bits => (a + ·)) (one f.rn.toFin)) (one f.rm.toFin)

/-- The narrow forms clear bits 64 through 127. -/
theorem addV_high (v : Bank) (f : AddVector.Fields) (narrow : AddVector.wide f = false) :
    (addV v f).extractLsb' 64 64 = 0 := by
  have w : width false (AddVector.wide f) = 64 := by rw [narrow]; rfl
  have zero (x : BitVec (width false (AddVector.wide f))) : (x.zeroExtend 128).extractLsb' 64 64 = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have off := BitVec.getLsbD_of_ge x (64 + j) (by omega)
    simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, off]
    simp
  unfold addV
  cases h : AddVector.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact zero _

end OpenDoor.Lanes
end
end

section
/-! The struct as one number of 128 bits, and what a sum of two such numbers and its store leave behind. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.TwoRunSimdSteps (addV)
open IsaWitness.Forms.Impl.Forms.VectorArithmetic (AddVector.Fields)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
@[expose] public noncomputable section
namespace OpenDoor.Quad
open Claim.Memory Claim.Memory.WriteGen

abbrev fields : List Part := [⟨0, 4, 4, []⟩]
abbrev Four : Block := ⟨.reg 0, 16, 4, fields, .update, false, false⟩
abbrev Data := Contents fields
def pack (x : Data) : BitVec 128 := (x.1[3] +++ x.1[2]) +++ (x.1[1] +++ x.1[0])

theorem lane (x : Data) (i : Nat) (hi : i < 4) :
    (pack x).extractLsb' (i * 32) 32 = x.1[i] := by
  have low (a b : BitVec 64) (k : Nat) (fit : k + 32 ≤ 64) :
      (a +++ b).extractLsb' k 32 = b.extractLsb' k 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hj, show k + j < 64 by omega]
  unfold pack
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [low _ _ _ (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · rw [low _ _ _ (by decide)]
    exact BitVec.extractLsb'_append_eq_left
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_left

theorem view {x : Data} {V : Bytes} {p : BitVec 64} (h : Claim.Memory.Holds V p fields x) :
    Versions.wordView V (p + BitVec.ofNat 64 0) 16 (pack x) := by
  rw [BitVec.add_zero]
  intro j hj
  have hi : j / 4 < 4 := by omega
  have cell : Versions.wordView V (p + BitVec.ofNat 64 (0 + 4 * (j / 4))) 4 x.1[j / 4] := h.1 _ hi
  have byte := cell (j % 4) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 0 + 4 * (j / 4) + j % 4 = j by omega,
    ← lane x _ hi] at byte
  refine byte.trans (congrArg some ?_)
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [hk, show 8 * (j % 4) + k < 32 by omega, show j / 4 * 32 + (8 * (j % 4) + k) = 8 * j + k by omega]

theorem holds {x : Data} {V : Bytes} {p : BitVec 64} {d : BitVec 128}
    (h : Versions.wordView V p 16 d)
    (eq : ∀ i (hi : i < 4), d.extractLsb' (i * 32) 32 = x.1[i]) :
    Claim.Memory.Holds V p fields x := by
  refine ⟨fun i hi => ?_, trivial⟩
  have lt : i < 4 := hi
  have v := h.lane (4 * i) 4 (by omega)
  rw [show 8 * (4 * i) = i * 32 by omega, eq i lt] at v
  change Versions.wordView V (p + BitVec.ofNat 64 (0 + 4 * i)) 4 x.1[i]
  rw [Nat.zero_add]
  exact v

abbrev op : IsaWitness.Forms.Impl.Forms.VectorArithmetic.AddVector.Fields := ⟨1, 2, 1, 0, 0⟩
abbrev two (x : Simd.Snap) (a b : BitVec 128) := Simd.withLoad (Simd.withLoad x 0 a) 1 b
abbrev added (x : Simd.Snap) := Simd.withLoad x 0 (addV x.v op)

theorem sum (x : Simd.Snap) (a b : BitVec 128) (i : Nat) (hi : i < 4) :
    (addV (two x a b).v op).extractLsb' (i * 32) 32 = a.extractLsb' (i * 32) 32 + b.extractLsb' (i * 32) 32 := by
  have e : (addV (two x a b).v op).extractLsb' (i * 32) 32 =
      (Simd.read (two x a b).v 0).extractLsb' (i * 32) 32 + (Simd.read (two x a b).v 1).extractLsb' (i * 32) 32 :=
    OpenDoor.Lanes.addV_lane _ op (g := .vector (.word true)) rfl i hi
  unfold two Simd.withLoad at e
  simp only [Simd.read_put,
    BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq] at e
  exact e

abbrev start (s : State) : Simd.Snap := ⟨⟨s.regs.gpr, s.regs.SP_EL0, none, Claim.memory s⟩, Simd.bank s⟩
abbrev saved (s : State) (a b : BitVec 128) :=
  Simd.withStore (added (two (start s) a b)) .quad 0 (Four.base s + BitVec.ofNat 64 0)

theorem post {s : State} {all : List Area} {a b : BitVec 128} {z : Data}
    (mem : (⟨true, Four.base s, 16⟩ : Area) ∈ all)
    (spec : ∀ i (hi : i < 4), a.extractLsb' (i * 32) 32 + b.extractLsb' (i * 32) 32 = z.1[i]) :
    OthersUnchanged s all (saved s a b).core.V ∧ BlockHolds s Four (saved s a b).core.V z ∧
      Simd.Frame (Simd.bank s) (saved s a b).v := by
  let x := two (start s) a b
  have data : Simd.storeValue (added x) .quad 0 = addV x.v op := by
    show (Simd.read (Simd.put x.v 0 ((addV x.v op).zeroExtend 128)) 0).extractLsb' 0 128 = _
    rw [Simd.read_put]
    simp
  have eff : Versions.Effect (Claim.memory s) (saved s a b).core.V (Four.base s + BitVec.ofNat 64 0) 16 :=
    Versions.Effect.ofWord _ _ 16 _
  have new : Versions.wordView (saved s a b).core.V (Four.base s + BitVec.ofNat 64 0) 16 (addV x.v op) :=
    stored_view _ _ 16 data (by decide)
  rw [BitVec.add_zero] at new
  refine ⟨(OthersUnchanged.start s _).store mem rfl (by show 0 + 16 ≤ 16; decide) eff,
    ⟨holds new (fun i hi => (sum (start s) a b i hi).trans (spec i hi)),
      (PaddingKept.start s Four).store eff (by decide) (by decide) (fun _ => by decide)⟩, ?_⟩
  exact (((Simd.Frame.refl _).put 0 _ (fun l h => absurd (And.intro l h) (by decide))).put 1 _
    (fun l h => absurd (And.intro l h) (by decide))).put 0 _ (fun l h => absurd (And.intro l h) (by decide))

end OpenDoor.Quad
end
end

section
/-! Increment four 32-bit counters in place. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
@[expose] public noncomputable section
namespace OpenDoor.next4
open Claim.Memory Claim.Memory.WriteGen Steps.next4 OpenDoor.Quad

theorem rows : Layout.rowsOK listing width = true := by decide +kernel

/-- Addition in BitVec 32 wraps separately in each lane. -/
def inc (x : Data) : Data := (Vector.ofFn fun i : Fin 4 => x.1[i.val] + 1, ())
def value : State → Ins [Four] → Rows [] → (Answer.void).Value × Outs [Four] × Results [] :=
  fun _ xs _ => ((), (inc xs.1, ()), ())
abbrev mine (s : State) : List Area := [⟨true, below s 0, 0⟩, ⟨true, Four.base s, 16⟩]
abbrev site (i : Nat) : BitVec 64 := Layout.pc code.pc listing i
abbrev ones := 0x1000000010000000100000001#128

theorem cell (x : Data) (i : Nat) (hi : i < 4) :
    (pack x).extractLsb' (i * 32) 32 + ones.extractLsb' (i * 32) 32 = (inc x).1[i] := by
  have one : ∀ j < 4, ones.extractLsb' (j * 32) 32 = 1 := by decide +kernel
  rw [lane x i hi, one i hi]
  exact (Vector.getElem_ofFn (f := fun j : Fin 4 => x.1[j.val] + 1) hi).symm

/-- The five instructions update just the four counters at x0. -/
theorem result : WorksVector code [] [Four] [] [] [] false 0 .void [] (fun _ _ _ => True) (fun _ _ _ => 0)
    (some fun _ _ _ => 5) value := by
  intro plan E s l good det enter _ xs given ys _ _ n all _ _ enabled low lr
  have placed : Layout.Placed plan E code.pc listing width := l
  have block : BlockGiven Four E s xs.1 := given.1
  have mem : (⟨true, Four.base s, 16⟩ : Area) ∈ mine s := List.Mem.tail _ (List.Mem.head _)
  have span := block.span (all := mine s) (w := true) (off := 0) (n := 16) (al := 1) mem (by decide) (by decide) (by decide)
  have read := block.loadNow (Or.inr rfl) (by decide) (view (block.holds (Or.inr rfl)))
  let a := pack xs.1
  let x := two (start s) a ones
  have run0 := vector0.step (img := image) placed good det s (InAreas (mine s)) (start s) a span read
  have run1 := vector1.step (img := image) placed good det s (InAreas (mine s)) (Simd.withLoad (start s) 0 a)
  have run2 := vector2.step (img := image) placed good det s (InAreas (mine s)) x
  have run3 := vector3.step (img := image) placed good det s (InAreas (mine s)) (added x) span
    ((block.write (by decide)).sub 0 16 (by decide)).writeNormalOK
  obtain ⟨u, log, at4, snap⟩ := (((run0.seq run1).seq run2).seq run3) s enter ⟨startSnap s, rfl, enabled⟩
  obtain ⟨rest, holds, frame⟩ := post (a := a) (b := ones) (z := inc xs.1) mem (cell xs.1)
  obtain ⟨t, log', stop, kept, still, V, last, rest', holds'⟩ := SimdRecord.finish (i := 4)
    (Q := fun t => ∃ V, atState s s.regs.gpr s.regs.SP_EL0 none V t ∧
      OthersUnchanged s (mine s) V ∧ BlockHolds s Four V (inc xs.1))
    placed good det (by decide +kernel) at4 snap log low lr rfl frame (fun _ h => ⟨_, h, rest, holds⟩)
  exact ⟨5, t, (fun _ h => Option.some.inj h), log', stop, kept, still, _, V, last, (fun _ _ _ => rfl), trivial,
    (fun _ h => nomatch h), rest', ⟨holds'.written (valid_free _ (by decide) _), trivial⟩, trivial⟩

theorem every_run : type_of% (Claim.Memory.WorksVector.always result) := Claim.Memory.WorksVector.always result

end OpenDoor.next4
end
end

#print axioms OpenDoor.next4.result
#print axioms OpenDoor.next4.every_run
