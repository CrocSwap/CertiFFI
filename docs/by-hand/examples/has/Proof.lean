/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.has
import OpenDoor.has.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.CompareValue
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.ListClaimRules
/-! `int has(const struct item *p, long number)`: is an item with this number in the list? A list linked by pointers that is only read, of any length. No other function is called, nothing is assumed about one. -/
noncomputable section
namespace OpenDoor.has
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt (SpanAt)
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export (KitL1.onGpr KitL1.rd64G)
open Steps.has
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-! ## 0. The statement -/
/-- The items, from x0 over `next` at 0 up to a 0 pointer. 16 bytes each: `next` at 0, `number` at 8. Only read. -/
abbrev items : ListArg := ⟨⟨.reg 0, 0, 0⟩, ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩⟩
abbrev header : Header := { code := fun _ => OpenDoor.has.code, lists := [items], free18 := true, kept := 18, answer := .bits 0 0 32 }
abbrev Item := Contents items.node.parts
def Item.number (e : Item) : BitVec 64 := (show Vector (BitVec 64) 1 from e.2.1)[0]
/-- The items that stand in memory at the call, in the order of the list. -/
def nodes (m : header.Held) : List Item := m.lists.1
def answer (r : BitVec 32) : End header := .returns ⟨r, (), ⟨(), (), (), (), (), ((), ())⟩, []⟩
/-- 1 if one of the items holds the number in x1, else 0. For an empty list 0. -/
def value (c : header.Seen) (m : header.Held) (e : End header) : Prop :=
  e = answer (if ((nodes m).map Item.number).contains (c.x 1) then 1 else 0)
theorem sound : header.sound 0 = true := by rfl

/-! ## 1. What the ways do to the registers -/
theorem cmp (g : Vector (BitVec 64) 31) : condHolds 1 (AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (KitL1.onGpr g)).2 = decide (g[2] ≠ g[1]) := by
  change condHolds 1#4 (FlagValue.arithmetic true (KitL1.rd64G 2 g) (KitL1.rd64G 1 g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g 2 (by decide), WordResult.read64 g 1 (by decide), CompareValue.sub_ne (.inr rfl)]
  rfl
theorem compared (t : StateSnap) (d : BitVec 64) : ∃ fl, (path3.after5 image t d).fl = some fl ∧ condHolds 1 fl = decide (d ≠ t.g[1]) := by
  dsimp only [path3.after5, path3.after4]
  refine ⟨_, rfl, ?_⟩
  rw [cmp, Transfer.loadX]
  simp
theorem others (t : StateSnap) (d : BitVec 64) (j : Nat) (hj : j < 31) (ne : j ≠ 2) : (path3.after6 image t d).g[j] = t.g[j] := by
  dsimp only [path3.after6, path3.after5, path3.after4]
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
theorem next0 (t : StateSnap) (d p : BitVec 64) : (path3.after2 image t d p).g[0] = p := by
  dsimp only [path3.after2]
  rw [Transfer.loadX]; simp
theorem nextOthers (t : StateSnap) (d p : BitVec 64) (j : Nat) (hj : j < 31) (nz : j ≠ 0) (ne : j ≠ 2) : (path3.after2 image t d p).g[j] = t.g[j] := by
  dsimp only [path3.after2]
  rw [Vector.getElem_setIfInBounds_ne hj (by omega)]
  exact others t d j hj ne

/-! ## 2. What a node gives, in the words of the claim -/
abbrev ptr (s : State) (i : Nat) := (items.chain.place i).address s
variable {plan : AccessPlan} {E : Env} {P : BitVec 64 → Prop} {s : State} {ns : List Item} {t t' : StateSnap} {i j n : Nat} {r : BitVec 64}
theorem base_at (g : ListGiven items E s ns) (h : i < ns.length) : (items.at i).base s = ptr s i :=
  (Linked.base_eq (c := items.chain) (b := items.node) (g.ends.1 i h)).symm.trans (BitVec.sub_zero _)
/-- `P` allows all nodes: that is what the claim's list of areas says. -/
def Allows (P : BitVec 64 → Prop) (s : State) (ns : List Item) : Prop := ∀ q, InAreas (items.areas s ns.length) q → P q
theorem number_ok (g : ListGiven items E s ns) (al : Allows P s ns) (h : i < ns.length) (cur : t.g[0] = ptr s i) (mem : t.V = memory s) :
    SpanAt P (baseOf t.g t.sp 0 + BitVec.ofInt 64 8) 8 8 ∧ ReadOK s t.V (baseOf t.g t.sp 0 + BitVec.ofInt 64 8) 8 ns[i].number := by
  have f : Linked.Field items.node.parts ns[i] 8 8 ns[i].number := .there (.here (j := 0) (by decide))
  obtain ⟨a, b⟩ := given_load (l := items) (all := items.areas s ns.length) (wr := false) (al := 8) g (.inl rfl) h f (List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩) (by decide) (by decide) (by decide)
  rw [base_at g h, ← cur] at a b
  rw [mem]
  exact ⟨⟨a.low, a.aligned, fun x hx => al _ (a.covers x hx)⟩, b⟩
theorem next_ok (g : ListGiven items E s ns) (al : Allows P s ns) (h : i < ns.length) (cur : t.g[0] = ptr s i) (mem : t.V = memory s) :
    SpanAt P (baseOf t.g t.sp 0 + BitVec.ofInt 64 0) 8 8 ∧ ReadOK s t.V (baseOf t.g t.sp 0 + BitVec.ofInt 64 0) 8 (ptr s (i + 1)) := by
  have f : Linked.Field items.node.parts ns[i] 0 8 ((show Vector (BitVec 64) 1 from ns[i].1)[0]) := .here (j := 0) (by decide)
  obtain ⟨a, b⟩ := given_load (l := items) (all := items.areas s ns.length) (wr := false) (al := 8) g (.inl rfl) h f (List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩) (by decide) (by decide) (by decide)
  have e := (number_of_view b.bytes).symm
  rw [base_at g h] at a b e
  rw [e.trans (given_next g h), ← cur] at b
  rw [← cur] at a
  rw [mem]
  exact ⟨⟨a.low, a.aligned, fun x hx => al _ (a.covers x hx)⟩, b⟩

/-! ## 3. Ways one after the other, up to a return -/
/-- What holds beside x0 all the time: nothing is written, x1 is as at the call, and only x0 and x2 change. -/
structure Same (s : State) (t : StateSnap) : Prop where
  sp : t.sp = s.regs.SP_EL0
  mem : t.V = memory s
  kept : ∀ j (hj : j < 31), j ≠ 0 → j ≠ 2 → t.g[j] = s.regs.gpr[j]
def Finishes (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) (s : State) (r : BitVec 64) (u : State) : Prop :=
  ∃ (i k : Nat) (w : State) (out : StateSnap), Run E k u w ∧ At E (site image i) w ∧ Layout.retOK listing i = true ∧ atSnap s out w ∧ Recorded plan E P k u w ∧ Same s out ∧ out.g[0] = r
def From (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) (s : State) (i : Nat) (t : StateSnap) (r : BitVec 64) : Prop := ∀ u, At E (site image i) u → atSnap s t u → Finishes plan E P s r u
theorem From.step (path : RecordedContractN plan E P n (site image i) (site image j) (atSnap s t) (atSnap s t')) (more : From plan E P s j t' r) : From plan E P s i t r := by
  intro u here snap
  obtain ⟨v, moved, there, snap', log⟩ := path u here snap
  obtain ⟨x, k, w, out, run2, a2, ret, snap2, log2, all⟩ := more v there snap'
  exact ⟨x, _, w, out, moved.append run2, a2, ret, snap2, log.append log2, all⟩
theorem From.last (path : RecordedContractN plan E P n (site image i) (site image j) (atSnap s t) (atSnap s t')) (ret : Layout.retOK listing j = true) (h : Same s t') (x0 : t'.g[0] = r) : From plan E P s i t r := by
  intro u here snap
  obtain ⟨v, moved, there, snap', log⟩ := path u here snap
  exact ⟨j, _, v, t', moved, there, ret, snap', log, h, x0⟩

/-! ## 4. The walk -/
/-- 1 if one of these items holds the number in x1. -/
def found (s : State) (es : List Item) : BitVec 64 := if (es.map Item.number).contains s.regs.gpr[1] then 1 else 0
theorem one (g : Vector (BitVec 64) 31) : IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) g = 1#64 := by
  change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 1#64
  decide +kernel
theorem nought (g : Vector (BitVec 64) 31) : IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) g = 0#64 := by
  change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 0#64
  decide +kernel
theorem loop (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (g : ListGiven items E s ns) (al : Allows P s ns) :
    ∀ n i, i + n = ns.length → i < ns.length → ∀ t, Same s t → t.g[0] = ptr s i → From plan E P s 4 t (found s (ns.drop i)) := by
  intro n
  induction n with
  | zero => intro i len h; omega
  | succ n ih =>
    intro i len h t same cur
    obtain ⟨span4, perm4⟩ := number_ok g al h cur same.mem
    obtain ⟨fl, hf, test⟩ := compared t ns[i].number
    have x1 : t.g[1] = s.regs.gpr[1] := same.kept 1 (by decide) (by decide) (by decide)
    have cons : ns.drop i = ns[i] :: ns.drop (i + 1) := List.drop_eq_getElem_cons h
    by_cases eq : ns[i].number = s.regs.gpr[1]
    · have r : found s (ns.drop i) = 1#64 := by unfold found; rw [cons, List.map_cons, List.contains_cons, eq, BEq.rfl, Bool.true_or]; rfl
      rw [r]
      refine From.last (path4.body (img := image) l good det s P t ns[i].number span4 perm4 ⟨fl, hf, by rw [test, x1, eq]; simp⟩) (by decide +kernel) ⟨same.sp, same.mem, fun j hj a b => ?_⟩ ?_
      · dsimp only [path4.out, path4.after7]
        rw [Vector.getElem_setIfInBounds_ne hj (by omega)]
        exact (others t _ j hj b).trans (same.kept j hj a b)
      · dsimp only [path4.out, path4.after7]
        rw [one]; simp
    have r : found s (ns.drop i) = found s (ns.drop (i + 1)) := by
      unfold found; rw [cons, List.map_cons, List.contains_cons, beq_eq_false_iff_ne.mpr (Ne.symm eq), Bool.false_or]
    rw [r]
    have ne : ∃ fl, (path3.after5 image t ns[i].number).fl = some fl ∧ condHolds 1 fl = true := ⟨fl, hf, by rw [test, x1]; exact decide_eq_true eq⟩
    obtain ⟨span2, perm2⟩ := next_ok (t := path3.after6 image t ns[i].number) g al h ((others t _ 0 (by decide) (by decide)).trans cur) same.mem
    have z := CompareValue.cbzX _ 0 (by decide) (next0 t ns[i].number (ptr s (i + 1)))
    have still : Same s (path3.out image t ns[i].number (ptr s (i + 1))) := ⟨same.sp, same.mem, fun j hj a b => (nextOthers t _ _ j hj a b).trans (same.kept j hj a b)⟩
    by_cases e : i + 1 = ns.length
    · have zero : ptr s (i + 1) = 0 := e ▸ g.ends.2
      have none : found s (ns.drop (i + 1)) = 0#64 := by rw [e, List.drop_length]; rfl
      rw [none]
      exact From.last (path2.body (img := image) l good det s P t ns[i].number (ptr s (i + 1)) span4 perm4 ne span2 perm2 (z.trans (decide_eq_true zero))) (by decide +kernel) still ((next0 t _ _).trans zero)
    · exact From.step (path3.body (img := image) l good det s P t ns[i].number (ptr s (i + 1)) span4 perm4 ne span2 perm2 (z.trans (decide_eq_false (g.ends.1 (i + 1) (by omega)))))
        (ih (i + 1) (by omega) (by omega) _ still (next0 t _ _))
theorem from_entry (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (g : ListGiven items E s ns) (al : Allows P s ns) : From plan E P s 0 (initial s) (found s ns) := by
  have start : Same s (initial s) := ⟨rfl, rfl, fun _ _ _ _ => rfl⟩
  have test : cbzIsZero 1 0 (initial s).g = decide (ptr s 0 = 0#64) := CompareValue.cbzX (initial s).g 0 (by decide) (v := ptr s 0) rfl
  by_cases e : ns.length = 0
  · have z : ptr s 0 = 0 := e ▸ g.ends.2
    rw [List.eq_nil_of_length_eq_zero e]
    refine From.last (path1.body (img := image) l good det s P (initial s) (by rw [test.trans (decide_eq_true z)]; rfl)) (by decide +kernel) ⟨rfl, rfl, fun j hj a b => ?_⟩ ?_
    · dsimp only [path1.out, path1.after9]
      rw [Vector.getElem_setIfInBounds_ne hj (by omega)]; rfl
    · dsimp only [path1.out, path1.after9]
      rw [nought]; simp [found]
  · exact From.step (path0.body (img := image) l good det s P (initial s) (by rw [test.trans (decide_eq_false (g.ends.1 0 (by omega)))]; rfl))
      (loop l good det g al ns.length 0 (by omega) (by omega) _ ⟨rfl, rfl, fun _ _ _ _ => rfl⟩ rfl)

/-! ## 5. The theorem -/
theorem works : WorksJoint header () 0 (fun _ _ => True) (fun _ _ => 0) none value (fun _ _ => []) := by
  refine ⟨by intro e he; simp at he, ?_⟩
  intro plan E s l good det start own h m
  dsimp only
  intro pre
  obtain ⟨_, _, _, given, _⟩ := pre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨list, _⟩⟩ := given
  have al : Allows (InAreas (header.allAreas 0 s h 0 m ++ header.errnoArea own)) s m.lists.1 := fun q ⟨a, mem, in_⟩ =>
    ⟨a, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ mem))), in_⟩
  obtain ⟨i, k, u, out, moved, here, ret, snap, log, same, x0⟩ := from_entry l good det list al s start (startSnap s)
  refine Memory.ofRun l good det moved here ret snap log (fun j hj ge => same.kept j hj (by omega) (by omega)) fun t end_ => ?_
  refine ⟨nofun, answer (if ((nodes m).map Item.number).contains (arg 64 s 1) then 1 else 0), rfl, nofun, out.g, out.V, rfl, ⟨end_.1, end_.2.1, end_.2.2.1.trans same.sp, trivial, end_.2.2.2.2⟩,
    fun j hj ge _ => same.kept j hj (by have : 18 ≤ j := ge; omega) (by have : 18 ≤ j := ge; omega), rfl, ?_, by simp, trivial, trivial, ?_, ?_⟩
  · show reg 32 out.g 0 = _
    rw [arg_64 s 1 (by decide), reg_low out.g 0 (by decide) (by decide), x0]
    unfold found nodes
    split <;> rfl
  · intro q far; rw [same.mem]
  · exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩⟩
end OpenDoor.has
end
