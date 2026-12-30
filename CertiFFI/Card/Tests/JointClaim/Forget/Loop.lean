/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Entry
import CertiFFI.Card.Tests.JointClaim.Forget.Paths

/-! At instruction 5, x2 points at item i. All earlier comparisons missed. A mismatch either reaches the null link or advances to i + 1. -/
noncomputable section
namespace CertiFFI.Card.Tests.Forget
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Walk CertiFFI.Card.Entry.CallSafety.Versions
open Fields
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Tests.Forget CertiFFI.Card.Tests.Forget.Steps.forget
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)

abbrev G := Vector (BitVec 64) 31
abbrev pair := IsaWitness.Release.Export.SvebM1b.pair16
abbrev fars (own : Own) (s : State) := H.fars 0 own s
variable {plan : AccessPlan} {E : Env} {s : State} {own : Own} {m : H.Held} {i : Nat}
  {t : StateSnap} {a b : BitVec 64} {Done : History → State → Prop}

structure Context (plan : AccessPlan) (E : Env) (s : State) (own : Own) (m : H.Held)
    : Prop extends Facts E s own m where
  placed : Steps.forget.Loaded image plan E
  good : E.Safe
  det : CodeDet E.code
  awayPlan : NoFar plan (fars own s)

abbrev Rest (plan : AccessPlan) (E : Env) (s : State) (own : Own) (m : H.Held)
    (Done : History → State → Prop) (i : Nat) :=
  HeapRest plan E (scope s m) (fars own s) own Done s s [] (site image i)

theorem inScope {p : BitVec 64} {w al : Nat} (r : SpanAt (InAreas (ours s m)) p w al) :
    SpanAt (scope s m []) p w al := by
  refine ⟨r.low,r.aligned,fun i hi => ?_⟩
  have e : H.mine (hs s m) [] = hs s m := by
    change (hs s m).filter (fun _ => true) = _
    simp
  by_cases h : InBlocks (hs s m) (p + BitVec.ofNat 64 i)
  · right
    rwa [e]
  · exact .inl ⟨r.covers i hi,h⟩

theorem pairView {V : Bytes} {p : BitVec 64}
    (lo : wordView V (p + 8#64) 8 a) (hi : wordView V (p + 16#64) 8 b) :
    wordView V (p + 8#64) 16 (pair a b) := by
  intro j hj
  change V _ = some ((b +++ a).extractLsb' (8*j) 8)
  by_cases h : j < 8
  · rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
    exact lo j h
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega), show 8*j-64 = 8*(j-8) by omega]
    have e : p + 8#64 + BitVec.ofNat 64 j = p + 16#64 + BitVec.ofNat 64 (j-8) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show 8 + j = 16 + (j-8) by omega]
    rw [e]
    exact hi (j-8) (by omega)

theorem Facts.readPair (f : Facts E s own m) (hi : i < (nodes m).length) :
    SpanAt (scope s m []) (ptr s i + 8#64) 16 8 ∧
    ReadOK s (memory s) (ptr s i + 8#64) 16 (pair (ptr s (i+1)) ((nodes m)[i]'hi).data) := by
  have g := f.list.each i hi
  have h := (g.read (.inr rfl)).2.1
  rw [← f.next hi]
  exact ⟨inScope (g.span (f.nodeSlot hi).mem (off := 8) (show 8+16 ≤ 24 by decide) (show 8 % 8 = 0 by decide) (by decide)),
    g.loadNow (.inr rfl) (off := 8) (show 8+16 ≤ 24 by decide)
      (pairView ((fieldNext _).view h) ((fieldData _).view h))⟩

theorem Facts.readHead (f : Facts E s own m) :
    SpanAt (scope s m []) (ends.base s + 0#64) 8 8 ∧
    ReadOK s (memory s) (ends.base s + 0#64) 8 (ptr s 0) := by
  rw [← f.first]
  exact ⟨inScope (f.head.span f.headSlot.mem (off := 0) (by decide) (by decide) (by decide)),
    f.head.loadNow (.inr rfl) (off := 0) (by decide) (((f.head.read (.inr rfl)).2.1).1 0 (by decide))⟩

def Saved (s : State) (g : G) := ∀ j (h : j < 31), 18 ≤ j → g[j] = s.regs.gpr[j]
theorem Saved.put {g : G} (h : Saved s g) {j : Nat} (lt : j < 18) (v : BitVec 64) :
    Saved s (g.setIfInBounds j v) := by
  intro k hk ge
  rw [Vector.getElem_setIfInBounds_ne _ (by omega)]
  exact h k hk ge

structure Inv (s : State) (m : H.Held) (i : Nat) (t : StateSnap) : Prop where
  lt : i < (nodes m).length
  ear : Earlier s m i
  sp : t.sp = s.regs.SP_EL0
  mem : t.V = memory s
  saved : Saved s t.g
  x1 : t.g[1] = key s
  x2 : t.g[2] = ptr s i
  x4 : t.g[4] = ends.base s

structure Miss (s : State) (m : H.Held) (t : StateSnap) : Prop where
  ear : Earlier s m (nodes m).length
  sp : t.sp = s.regs.SP_EL0
  mem : t.V = memory s
  saved : Saved s t.g
  zero : t.g[0] = 0#64

theorem zeroShift (x : BitVec 64) : x <<< (0:Int) = x := BitVec.shiftLeft_zero x
theorem mov (t : StateSnap) : (path2.after5 image t).g = t.g.setIfInBounds 0 t.g[2] := by
  change t.g.setIfInBounds 0 (0#64 ||| (t.g[2] <<< (0:Int))) = _
  rw [zeroShift, BitVec.zero_or]
theorem startG (t : StateSnap) (a : BitVec 64) :
    (path1.out image t a).g = (t.g.setIfInBounds 2 a).setIfInBounds 4 t.g[0] := by
  let g := t.g.setIfInBounds 2 a
  change g.setIfInBounds 4 (0#64 ||| (g[0] <<< (0:Int))) = _
  rw [zeroShift, BitVec.zero_or]
  unfold g
  rw [Vector.getElem_setIfInBounds_ne _ (by decide)]
theorem nop31 (g : G) (x : BitVec 64) : g.setIfInBounds 31 x = g := by
  ext j hj
  rw [Vector.getElem_setIfInBounds,ite_eq_right (by omega)]

abbrev iterG (t : StateSnap) (a b : BitVec 64) :=
  ((t.g.setIfInBounds 0 t.g[2]).setIfInBounds 2 a).setIfInBounds 3 b

theorem bodyG (t : StateSnap) (a b : BitVec 64) :
    (path2.after8 image t a b).g = iterG t a b := by
  dsimp only [path2.after8,path2.after7]
  rw [nop31]
  dsimp only [path2.after6]
  rw [mov]

theorem cmpG (g : G) :
    (AddSubShift.result true true ⟨1,0,1,0,3,31⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).2 =
      FlagValue.arithmetic true g[3] g[1] := by
  change FlagValue.arithmetic true g[3] (g[1] <<< (0:Int)) = _
  rw [zeroShift]

theorem guard8 (t : StateSnap) (a b : BitVec 64) :
    ∃ fl, (path2.after7 image t a b).fl = some fl ∧ condHolds 1 fl = decide (b ≠ t.g[1]) := by
  refine ⟨_, rfl, ?_⟩
  rw [cmpG, show (1 : BitVec 4) = 1#4 by rfl, CompareValue.sub_ne (.inr rfl)]
  simp [path2.after6,mov]

theorem cbz2 (g : G) : cbzIsZero 1 2 g = (g[2] == 0#64) := rfl
theorem guard4 (t : StateSnap) (a b : BitVec 64) :
    cbzIsZero 1 2 (path2.after8 image t a b).g = (a == 0#64) := by
  rw [cbz2, bodyG]
  simp [iterG]
theorem guard1 (t : StateSnap) (a : BitVec 64) :
    cbzIsZero 1 2 (path0.after0 image t a).g = (a == 0#64) := by
  rw [cbz2]
  change ((t.g.setIfInBounds 2 a)[2] == 0#64) = _
  simp

theorem stepBase (t : StateSnap) :
    baseOf (path2.after5 image t).g (path2.after5 image t).sp 2 = t.g[2] := by
  change (path2.after5 image t).g[2] = _
  rw [mov,Vector.getElem_setIfInBounds_ne _ (by decide)]

theorem Inv.load (r : Inv s m i t) (f : Facts E s own m) :
    let p := baseOf (path2.after5 image t).g (path2.after5 image t).sp 2 + BitVec.ofInt 64 8
    SpanAt (scope s m []) p 16 8 ∧ ReadOK s (path2.after5 image t).V p 16 (pair (ptr s (i+1)) ((nodes m)[i]'r.lt).data) := by
  dsimp only
  rw [stepBase, r.x2, show (path2.after5 image t).V = t.V by rfl, r.mem]
  exact f.readPair r.lt

theorem initInv (hi : 0 < (nodes m).length) :
    Inv s m 0 (path1.out image (initial s) (ptr s 0)) := by
  have z : Saved s (initial s).g := fun _ _ _ => rfl
  refine ⟨hi,fun _ _ h => absurd h (Nat.not_lt_zero _),rfl,rfl,?_,?_,?_,?_⟩
  · rw [startG]; exact (z.put (by decide) _).put (by decide) _
  · rw [startG]; simp; rfl
  · rw [startG]; simp
  · rw [startG]; simp; rfl

theorem movZero (g : G) : IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,0,0⟩ g = 0#64 := by
  simp [IsaWitness.Release.Export.KitL1.moveWideG, MoveWide.moveResult,
    show (ArmFull.MoveWideOp.MoveWideOp_Z == .MoveWideOp_K) = false from rfl,
    show (ArmFull.MoveWideOp.MoveWideOp_Z == .MoveWideOp_N) = false from rfl]
  decide +kernel

theorem outZero (t : StateSnap) (x : BitVec 64) : (path0.out image t x).g =
    (t.g.setIfInBounds 2 x).setIfInBounds 0 0#64 := by
  dsimp only [path0.out,path0.after20]
  rw [movZero]
  rfl

theorem outZero2 (t : StateSnap) (x y : BitVec 64) : (path2.out image t x y).g =
    (path2.after8 image t x y).g.setIfInBounds 0 0#64 := by
  dsimp only [path2.out,path2.after20]
  rw [movZero]
  rfl

theorem miss0 (e : (nodes m).length = 0) :
    Miss s m (path0.out image (initial s) (ptr s 0)) := by
  have z : Saved s (initial s).g := fun _ _ _ => rfl
  refine ⟨fun j hj => False.elim (by omega),rfl,rfl,?_,?_⟩
  all_goals rw [outZero]
  · exact (z.put (j := 2) (by decide) (ptr s 0)).put (j := 0) (by decide) 0
  · change (((initial s).g.setIfInBounds 2 (ptr s 0)).setIfInBounds 0 0#64)[0] = _
    simp

theorem Inv.more (r : Inv s m i t) (ne : ((nodes m)[i]'r.lt).data ≠ key s) : Earlier s m (i+1) := by
  intro j hj h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | l
  · subst j; exact ne
  · exact r.ear j hj l

theorem Inv.keep (r : Inv s m i t) (a b : BitVec 64) : Saved s (iterG t a b) :=
  ((r.saved.put (by decide) _).put (by decide) _).put (by decide) _

theorem Inv.again (r : Inv s m i t) (ne : ((nodes m)[i]'r.lt).data ≠ key s)
    (lt : i+1 < (nodes m).length) :
    Inv s m (i+1) (path3.out image t (ptr s (i+1)) ((nodes m)[i]'r.lt).data) := by
  refine ⟨lt,r.more ne,r.sp,r.mem,?_,?_,?_,?_⟩
  all_goals dsimp only [path3.out,path3.after4]
  all_goals rw [show (path3.after8 image t _ _).g = iterG t (ptr s (i+1)) ((nodes m)[i]'r.lt).data from bodyG ..]
  · exact r.keep _ _
  · simpa [iterG] using r.x1
  · simp [iterG]
  · simpa [iterG] using r.x4

theorem Inv.endMiss (r : Inv s m i t) (ne : ((nodes m)[i]'r.lt).data ≠ key s)
    (eq : i+1 = (nodes m).length) :
    Miss s m (path2.out image t (ptr s (i+1)) ((nodes m)[i]'r.lt).data) := by
  have e := r.more ne
  rw [eq] at e
  refine ⟨e,r.sp,r.mem,?_,?_⟩
  all_goals
    rw [outZero2,bodyG]
  · exact (r.keep _ _).put (by decide) _
  · simp

def OnHit (plan : AccessPlan) (E : Env) (s : State) (own : Own) (m : H.Held) (Done : History → State → Prop) :=
  ∀ i t (r : Inv s m i t), ((nodes m)[i]'r.lt).data = key s → Rest plan E s own m Done 5 t
def OnMiss (plan : AccessPlan) (E : Env) (s : State) (own : Own) (m : H.Held) (Done : History → State → Prop) :=
  ∀ t, Miss s m t → Rest plan E s own m Done 21 t

theorem loopStep (c : Context plan E s own m) (miss : OnMiss plan E s own m Done)
    (r : Inv s m i t) (ne : ((nodes m)[i]'r.lt).data ≠ key s)
    (rest : ∀ w, Inv s m (i+1) w → Rest plan E s own m Done 5 w) :
    Rest plan E s own m Done 5 t := by
  let x := ptr s (i+1)
  let y := ((nodes m)[i]'r.lt).data
  have h := r.load c.toFacts
  have g : ∃ fl, (path2.after7 image t x y).fl = some fl ∧ condHolds 1 fl = true := by
    have d : decide (y ≠ t.g[1]) = true := decide_eq_true (by rw [r.x1]; exact ne)
    exact d ▸ guard8 t x y
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ (nodes m).length from r.lt) with eq | lt
  · have zero : x = 0#64 := by unfold x; rw [eq]; exact c.list.ends.2
    have z := (guard4 t x y).trans (beq_iff_eq.mpr zero)
    have p := path2.body c.placed c.good c.det s (scope s m []) t x y h.1 h.2 g z
    exact HeapRest.path c.awayPlan p (miss _ (r.endMiss ne eq))
  · have nz : x ≠ 0#64 := c.list.ends.1 _ lt
    have z := (guard4 t x y).trans (beq_eq_false_iff_ne.mpr nz)
    have p := path3.body c.placed c.good c.det s (scope s m []) t x y h.1 h.2 g z
    exact HeapRest.path c.awayPlan p (rest _ (r.again ne lt))

theorem loopRest (c : Context plan E s own m) (miss : OnMiss plan E s own m Done)
    (hit : OnHit plan E s own m Done) (r : Inv s m i t) :
    Rest plan E s own m Done 5 t := by
  suffices ∀ n j w, (nodes m).length ≤ j+n → Inv s m j w → Rest plan E s own m Done 5 w from
    this (nodes m).length i t (by omega) r
  intro n
  induction n with
  | zero => intro j w le u; have := u.lt; omega
  | succ n ih =>
    intro j w le u
    by_cases eq : ((nodes m)[j]'u.lt).data = key s
    · exact hit j w u eq
    · exact loopStep c miss u eq (fun v => ih _ v (by omega))

theorem searchRest (c : Context plan E s own m) (miss : OnMiss plan E s own m Done)
    (hit : OnHit plan E s own m Done) :
    Rest plan E s own m Done 0 (initial s) := by
  have h := c.toFacts.readHead
  rcases Nat.eq_zero_or_pos (nodes m).length with eq | lt
  · have zero : ptr s 0 = 0#64 := by have z := c.list.ends.2; rw [eq] at z; exact z
    have z := (guard1 (initial s) (ptr s 0)).trans (beq_iff_eq.mpr zero)
    have p := path0.body c.placed c.good c.det s (scope s m []) (initial s) (ptr s 0) h.1 h.2 z
    exact HeapRest.path c.awayPlan p (miss _ (miss0 eq))
  · have nz : ptr s 0 ≠ 0#64 := c.list.ends.1 _ lt
    have z := (guard1 (initial s) (ptr s 0)).trans (beq_eq_false_iff_ne.mpr nz)
    have p := path1.body c.placed c.good c.det s (scope s m []) (initial s) (ptr s 0) h.1 h.2 z
    exact HeapRest.path c.awayPlan p (loopRest c miss hit (initInv lt))
