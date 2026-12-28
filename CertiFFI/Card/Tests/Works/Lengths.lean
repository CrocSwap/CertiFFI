/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import CertiFFI.Card.Entry.CallSafety.ByteAccess
import CertiFFI.Card.Entry.CallSafety.Finish
import CertiFFI.Card.Entry.CallSafety.LayoutPlan
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Entry.CallSafety.PlatformEntry

/-! The two forms of `Length` that stand for old claims, and one small certificate for each.
1. `asMany`: `TwoArrays` and `SearchTwo` with an end address are cases of `Works`. 2. `anywhere`: so is `Tables` for one table with alignment 1.
3. `Count.certified`: how many elements the second array has. 4. `Sum.certified`: the sum of a table of two numbers that starts at an odd address. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory.LengthDemo

/-! ## 1. Old claims about two arrays with an end address -/
abbrev two (size ptr bound size' ptr' : Nat) : List ArrayArg := [⟨size, .reg ptr, .endAt bound, .read⟩, ⟨size', .reg ptr', .asMany ptr bound size, .read⟩]

section
variable {E : Env} {s : State} {size ptr bound size' ptr' : Nat} {xs : List (BitVec (size * 8))} {ys : List (BitVec (size' * 8))}

theorem elements_of (h : ArrayGiven ⟨size, .reg ptr, .endAt bound, .read⟩ E s xs) : Elements size ptr true bound s xs where
  count := h.count
  low := h.low
  aligned := h.aligned
  read := fun _ hi => h.loadNow (Or.inl rfl) hi ((h.read (Or.inl rfl)).2.get hi)
theorem beside_of (h : ArrayGiven ⟨size, .reg ptr, .endAt bound, .read⟩ E s xs) (k : ArrayGiven ⟨size', .reg ptr', .asMany ptr bound size, .read⟩ E s ys)
    (pos : 0 < size) : Beside size' ptr' xs.length s ys where
  same := h.asMany k pos
  low := by rw [h.asMany k pos]; exact k.low
  aligned := k.aligned
  read := fun _ hi => k.loadNow (Or.inl rfl) hi ((k.read (Or.inl rfl)).2.get hi)

/-- The empty stack area adds no byte. -/
theorem scope_two {a p q : BitVec 64} {m n : Nat} :
    InAreas [⟨true, a, 0⟩, ⟨false, p, m⟩, ⟨false, q, n⟩] = fun x => bytes p m x ∨ bytes q n x := by
  funext x
  apply propext
  constructor
  · rintro ⟨_, mem, i, hi, e⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact absurd hi (Nat.not_lt_zero i)
    rcases List.mem_cons.1 mem with rfl | mem
    · exact Or.inl ⟨i, hi, e⟩
    · obtain rfl := List.mem_singleton.1 mem
      exact Or.inr ⟨i, hi, e⟩
  · rintro (⟨i, hi, e⟩ | ⟨i, hi, e⟩)
    · exact ⟨_, List.Mem.tail _ (List.Mem.head _), i, hi, e⟩
    · exact ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), i, hi, e⟩
theorem scope_one {a p : BitVec 64} {m : Nat} : InAreas [⟨true, a, 0⟩, ⟨false, p, m⟩] = fun x => bytes p m x := by
  funext x
  apply propext
  constructor
  · rintro ⟨_, mem, i, hi, e⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact absurd hi (Nat.not_lt_zero i)
    · obtain rfl := List.mem_singleton.1 mem
      exact ⟨i, hi, e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨_, List.Mem.tail _ (List.Mem.head _), i, hi, e⟩
end

section
variable {f : Code} {size ptr bound size' ptr' kept result : Nat}
  {steps : State → List (BitVec (size * 8)) → List (BitVec (size' * 8)) → Nat}

/-- For every `f`: the old claim gives the new one. -/
theorem works_of_two {bits : Nat} {value : State → List (BitVec (size * 8)) → List (BitVec (size' * 8)) → BitVec bits} (pos : 0 < size)
    (h : TwoArrays size f ptr true bound size' ptr' bits kept result steps value) :
    Works f [] [] (two size ptr bound size' ptr') [] [] false kept (.bits result 0 bits) [] (fun _ _ _ => True) (fun _ _ _ => 0)
      (some fun s _ ys => steps s ys.1 ys.2.1) (fun s _ ys => (value s ys.1 ys.2.1, (), ((), (), ()))) := by
  intro plan E s loaded safe det start _ _ _ ys sup _ n all _ _
  obtain ⟨us, bs, u⟩ := ys
  obtain ⟨g1, g2, _⟩ := sup
  have r := h plan E s loaded safe det start us (elements_of g1) bs (beside_of g1 g2 pos)
  have e : List.length (α := BitVec (size' * 8)) bs = List.length (α := BitVec (size * 8)) us := (g1.asMany g2 pos).symm
  show Returns plan E s (InAreas [⟨true, below s 0, 0⟩, ⟨false, arg 64 s ptr, size * List.length (α := BitVec (size * 8)) us⟩,
    ⟨false, arg 64 s ptr', size' * List.length (α := BitVec (size' * 8)) bs⟩]) (steps s us bs) _
  rw [scope_two, e]
  intro low ret
  obtain ⟨t, ran, log, pc, g, st, same, val⟩ := r low ret
  exact ⟨t, ran, log, pc, g, memory s, st, same, val, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, trivial, trivial, trivial, trivial⟩

/-- A search that returns the address of an element of the FIRST array, or the end. -/
theorem works_of_search {value : State → List (BitVec (size * 8)) → List (BitVec (size' * 8)) → Nat} (pos : 0 < size)
    (h : SearchTwo size f ptr true bound size' ptr' kept result (element size ptr) Claim.upTo steps value) :
    Works f [] [] (two size ptr bound size' ptr') [] [] false kept (.elementAt size ptr result) [] (fun _ _ _ => True) (fun _ _ _ => 0)
      (some fun s _ ys => steps s ys.1 ys.2.1) (fun s _ ys => (value s ys.1 ys.2.1, (), ((), (), ()))) := by
  intro plan E s loaded safe det start _ _ _ ys sup _ n all _ _
  obtain ⟨us, bs, u⟩ := ys
  obtain ⟨g1, g2, _⟩ := sup
  have r := h plan E s loaded safe det start us (elements_of g1) bs (beside_of g1 g2 pos)
  have e : List.length (α := BitVec (size' * 8)) bs = List.length (α := BitVec (size * 8)) us := (g1.asMany g2 pos).symm
  have len : lengths (two size ptr bound size' ptr') (us, bs, u) ptr = List.length (α := BitVec (size * 8)) us := ite_eq_left rfl
  show Returns plan E s (InAreas [⟨true, below s 0, 0⟩, ⟨false, arg 64 s ptr, size * List.length (α := BitVec (size * 8)) us⟩,
    ⟨false, arg 64 s ptr', size' * List.length (α := BitVec (size' * 8)) bs⟩]) (steps s us bs) _
  rw [scope_two, e]
  intro low ret
  obtain ⟨t, ran, log, pc, ⟨g, st, same, val⟩, inside⟩ := r low ret
  exact ⟨t, ran, log, pc, g, memory s, st, same, ⟨Nat.le_trans inside (Nat.le_of_eq len.symm), val⟩, fun _ h => absurd h List.not_mem_nil,
    fun _ _ => rfl, trivial, trivial, trivial, trivial⟩

/-- A search that returns the address of an element of the SECOND array, or 0. Its number of elements is that of the first. -/
theorem works_of_found {value : State → List (BitVec (size * 8)) → List (BitVec (size' * 8)) → Option Nat} (pos : 0 < size) (other : ptr ≠ ptr')
    (h : SearchTwo size f ptr true bound size' ptr' kept result (Claim.found size' ptr') Claim.within steps value) :
    Works f [] [] (two size ptr bound size' ptr') [] [] false kept (.found size' ptr' result) [] (fun _ _ _ => True) (fun _ _ _ => 0)
      (some fun s _ ys => steps s ys.1 ys.2.1) (fun s _ ys => (value s ys.1 ys.2.1, (), ((), (), ()))) := by
  intro plan E s loaded safe det start _ _ _ ys sup _ n all _ _
  obtain ⟨us, bs, u⟩ := ys
  obtain ⟨g1, g2, _⟩ := sup
  have r := h plan E s loaded safe det start us (elements_of g1) bs (beside_of g1 g2 pos)
  have e : List.length (α := BitVec (size' * 8)) bs = List.length (α := BitVec (size * 8)) us := (g1.asMany g2 pos).symm
  have len : lengths (two size ptr bound size' ptr') (us, bs, u) ptr' = List.length (α := BitVec (size * 8)) us :=
    (ite_eq_right (fun same : Place.reg ptr = Place.reg ptr' => other (Place.reg.inj same))).trans ((ite_eq_left rfl).trans e)
  show Returns plan E s (InAreas [⟨true, below s 0, 0⟩, ⟨false, arg 64 s ptr, size * List.length (α := BitVec (size * 8)) us⟩,
    ⟨false, arg 64 s ptr', size' * List.length (α := BitVec (size' * 8)) bs⟩]) (steps s us bs) _
  rw [scope_two, e]
  intro low ret
  obtain ⟨t, ran, log, pc, ⟨g, st, same, val⟩, inside⟩ := r low ret
  exact ⟨t, ran, log, pc, g, memory s, st, same, ⟨fun j hj => Nat.lt_of_lt_of_le (inside j hj) (Nat.le_of_eq len.symm), val⟩,
    fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, trivial, trivial, trivial, trivial⟩
end

/-! ### Two rows of the table of headers that no check of the header can show -/
/-- `meet .same` with `asMany`: for x0 = x1 the two areas are one, so the call is covered. With another number of elements it would not be. -/
theorem same_covered {E : Env} {s : State} {xs ys : List (BitVec (4 * 8))} (h : ArrayGiven ⟨4, .reg 0, .endAt 2, .update⟩ E s xs)
    (k : ArrayGiven ⟨4, .reg 1, .asMany 0 2 4, .read⟩ E s ys) (eq : arg 64 s 0 = arg 64 s 1) :
    ApartAll [(1, 2, .same)] [⟨true, below s 0, 0⟩, ⟨true, arg 64 s 0, 4 * xs.length⟩, ⟨false, arg 64 s 1, 4 * ys.length⟩] := by
  have len : xs.length = ys.length := h.asMany k (by decide)
  intro i j hi hj lt
  have three : j < 3 := hj
  rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
  · exact Or.inr (Or.inr (Or.inl ⟨List.mem_singleton.mpr rfl, eq, congrArg (4 * ·) len⟩))
/-- If the first array is empty, the second is covered with 0 elements. -/
theorem empty_covered {s : State} {p r size : Nat} (eq : arg 64 s r = arg 64 s p) :
    ((arg 64 s r).toNat - (arg 64 s p).toNat) / size = ([] : List (BitVec 32)).length := by
  rw [eq, Nat.sub_self, Nat.zero_div]
  rfl

/-! ## 2. A table of numbers of 8 bytes at any address -/
theorem table_of {E : Env} {s : State} {r n : Nat} {xs : List (BitVec (1 * 8))} (h : ArrayGiven ⟨1, .reg r, .anywhere n, .read⟩ E s xs) :
    Table.InputAt s (arg 64 s r) 8 n 1 (words8 xs) := by
  have count : xs.length = 8 * n := h.count
  have low : (arg 64 s r).toNat + 1 * xs.length ≤ 2 ^ 55 := h.low
  have len : (words8 xs).length = n := by rw [words8_length]; omega
  refine ⟨len, by omega, Nat.mod_one _, fun i hi => ?_⟩
  show ReadOK s (memory s) (arg 64 s r + BitVec.ofNat 64 (8 * i)) 8 (words8 xs)[i]
  rw [words8_get]
  exact h.load8 (Or.inl rfl) (by omega)

theorem works_of_table {bits : Nat} {f : Code} {r n kept result steps : Nat} {value : State → Uses bits [⟨r, 8, n, 1⟩]}
    (h : Tables bits f [⟨r, 8, n, 1⟩] kept result steps value) :
    Works f [] [] [⟨1, .reg r, .anywhere n, .read⟩] [] [] false kept (.bits result 0 bits) [] (fun _ _ _ => True) (fun _ _ _ => 0)
      (some fun _ _ _ => steps) (fun s _ ys => (value s (words8 ys.1), (), ((), ()))) := by
  intro plan E s loaded safe det start _ _ _ ys sup _ m all _ _
  obtain ⟨us, u⟩ := ys
  obtain ⟨g, _⟩ := sup
  have runs : Returns plan E s (fun p => bytes (arg 64 s r) (8 * n) p) steps fun t =>
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧ reg bits g result = value s (words8 us) :=
    h plan E s loaded safe det start (words8 us) (table_of g)
  have e : 1 * List.length (α := BitVec (1 * 8)) us = 8 * n := (Nat.one_mul _).trans g.count
  show Returns plan E s (InAreas [⟨true, below s 0, 0⟩, ⟨false, arg 64 s r, 1 * List.length (α := BitVec (1 * 8)) us⟩]) steps _
  rw [scope_one, e]
  intro low ret
  obtain ⟨t, ran, log, pc, g, st, same, val⟩ := runs low ret
  exact ⟨t, ran, log, pc, g, memory s, st, same, val, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, trivial, trivial, trivial⟩
/-- The check of the alignments is then the one of today for such a table. -/
example (f : Code) (r n : Nat) : alignedFor [⟨1, .reg r, .anywhere n, .read⟩] f = f.alignedTables := rfl

/-! ## What both examples use -/
def codeOf (count : Nat) (ops : Nat → Listing.Op) : Code :=
  ⟨0x600000, ⟨0, count, fun i => (ops i).encode, ops, fun i => (ops i).indices i⟩, fun _ => 1⟩
theorem addr_eq {a b x y : BitVec 64} (base : a = b) (offset : x = y) : a + x = b + y := by rw [base, offset]
theorem base_of {s : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} (h : g[0] = s.regs.gpr[0]) : baseOf g sp 0 = arg 64 s 0 := by
  show IsaWitness.Release.Export.KitL1.rd64G 0 g = s.regs.gpr[0]
  exact (WordResult.read64 g 0 (by decide)).trans h

/-- The bytes of a number, lowest first. -/
def bytesOf {n : Nat} (d : BitVec (n * 8)) : List (BitVec (1 * 8)) := (List.range n).map fun i => d.extractLsb' (8 * i) 8
theorem bytesOf_length {n : Nat} (d : BitVec (n * 8)) : (bytesOf d).length = n := by rw [bytesOf, List.length_map, List.length_range]
theorem words_of_read {s : State} {p : BitVec 64} {n : Nat} {d : BitVec (n * 8)} (h : ReadOK s (memory s) p n d) :
    StoreLoop.Words (memory s) p 1 (bytesOf d) := by
  intro i hi j hj
  have less : i < n := by rwa [bytesOf_length] at hi
  obtain rfl : j = 0 := by omega
  have e : (bytesOf d)[i]?.getD 0 = d.extractLsb' (8 * i) 8 := by
    unfold bytesOf
    rw [List.getElem?_map, List.getElem?_range less]
    rfl
  show memory s (p + BitVec.ofNat 64 (1 * i) + BitVec.ofNat 64 0) = some (((bytesOf d)[i]?.getD 0).extractLsb' (8 * 0) 8)
  rw [e, BitVec.add_zero, Nat.one_mul]
  exact (h.bytes i less).trans (congrArg some (extract_all _).symm)
theorem grant_of_read {s : State} {p : BitVec 64} {n : Nat} {d : BitVec (n * 8)} (h : ReadOK s (memory s) p n d) : Access.ReadGrant s p n :=
  ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩

/-! ## 3. `asMany`: how many elements the second array has
`size_t count(const uint8_t *begin, const uint8_t *end, const uint8_t *other) { return end - begin; }`
The model speaks of the second array only, so the proof needs `ArrayGiven.asMany`. -/
namespace Count
def ops : Nat → Listing.Op
  | 0 => .subShift ⟨1, 0, 0, 0, 1, 0⟩      -- sub x0, x1, x0
  | _ => .ret ⟨30⟩
def code : Code := codeOf 2 ops
theorem words : (List.range 2).map code.text.words = [0xcb000020, 0xd65f03c0] := by decide +kernel
theorem rows : Layout.rowsOK code.text code.width = true := by decide +kernel
abbrev arrays : List ArrayArg := two 1 0 1 1 2
abbrev value : State → Ins [] → Rows arrays → (Answer.bits 0 0 64).Value × Outs [] × Results arrays :=
  fun _ _ ys => (BitVec.ofNat 64 (List.length (α := BitVec (1 * 8)) ys.2.1), (), ((), (), ()))
theorem sound : Works.headerSound [] arrays [] [] 1 (.bits 0 0 64) [] 0 = true := by decide +kernel

def after (s : State) : StateSnap :=
  ⟨s.regs.gpr.setIfInBounds 0 (AddSubShift.result false true (⟨1, 0, 0, 0, 1, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr s.regs.gpr)).1,
    s.regs.SP_EL0, none, memory s⟩
theorem runs {plan : AccessPlan} {E : Env} {s : State} (P : BitVec 64 → Prop) (l : Layout.Placed plan E code.pc code.text code.width) (good : E.Safe)
    (det : CodeDet E.code) (start : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) :
    ∃ t, Run E 2 s t ∧ Recorded plan E P 2 s t ∧ t.regs._PC = E.ret ∧
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept 1 s g ∧ g[0] = s.regs.gpr[1] - s.regs.gpr[0] := by
  have step0 := stepSubShiftTimed good det (s₀ := s) (g := s.regs.gpr) (sp := s.regs.SP_EL0) (fl := none) (V := memory s) ⟨1, 0, 0, 0, 1, 0⟩
    (l.code 0 (by decide)) (l.code 1 (by decide)) (continues_of_ok (by decide +kernel)) (by decide +kernel)
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨u, _, ran, cur, snap⟩ := step0 s start (WriteGen.startSnap s)
  have log := Recorded.noData (P := P) ran det start (op := code.text.op 0) (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (by decide +kernel) (by decide +kernel) rfl
  have kept : Kept 1 s (after s).g := by
    intro j hj from1
    show (s.regs.gpr.setIfInBounds 0 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have value : (after s).g[0] = s.regs.gpr[1] - s.regs.gpr[0] := by
    show (s.regs.gpr.setIfInBounds 0 (AddSubShift.result false true (⟨1, 0, 0, 0, 1, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr s.regs.gpr)).1)[0] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_self]
    exact Scalar.subRegX s.regs.gpr 0 1 0 (by decide) (by decide)
  have snap : atSnap s (after s) u := snap
  exact Finish.atRet (i := 1) (k := 1) (steps := 2) l good det (by decide +kernel) ran cur snap log low link
    (kept 30 (by decide) (by decide)) (fun _ h => ⟨_, h, kept, value⟩) rfl

theorem works : Works code [] [] arrays [] [] false 1 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 0) (some fun _ _ _ => 2) value := by
  intro plan E s loaded good det start _ _ _ ys sup _ n all _ _ low link
  obtain ⟨us, bs, u⟩ := ys
  obtain ⟨g1, g2, _⟩ := sup
  have same : List.length (α := BitVec (1 * 8)) us = List.length (α := BitVec (1 * 8)) bs := g1.asMany g2 (by decide)
  have stop : s.regs.gpr[1] = s.regs.gpr[0] + BitVec.ofNat 64 (1 * List.length (α := BitVec (1 * 8)) us) := g1.count
  obtain ⟨t, ran, log, pc, g, st, kept, val⟩ := runs (InAreas all) loaded good det start low link
  have val : g[0] = BitVec.ofNat 64 (List.length (α := BitVec (1 * 8)) bs) := by
    rw [val, stop, same, Nat.one_mul, BitVec.add_comm, BitVec.add_sub_cancel]
  exact ⟨t, ran, log, pc, g, memory s, st, kept, val, fun _ h => absurd h List.not_mem_nil, OthersUnchanged.start s _, trivial, trivial, trivial, trivial⟩

/-! One call: two bytes at 2^32, two at 2^32 + 16. -/
namespace Example
def page (i : Nat) : BitVec 8 :=
  if 6291456 ≤ i ∧ i < 6291464 then (0xd65f03c0cb000020#64).extractLsb' (8 * (i - 6291456)) 8 else
  if i = 4294967296 then 5 else if i = 4294967297 then 6 else if i = 4294967312 then 7 else if i = 4294967313 then 8 else 0
def sites : List Nat := [6291456, 6291460]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 []
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 4294967296).setIfInBounds 1 4294967298).setIfInBounds 2 4294967312).setIfInBounds 30 stopPC,
  0x2000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 6291456#64
abbrev machine : Env := Platform.Linked.imageEnv page sites stopPC
def accessPlan : AccessPlan := Layout.plan (fun _ => code.pc) (fun _ => code.width) [code.text]

theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem loadedHere : Layout.Placed accessPlan machine code.pc code.text code.width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => code.width) (ts := [code.text]) (t := code.text) (by decide +kernel) (List.Mem.head _)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := code.text.words)
      (count := code.text.count) (ret := stopPC) (by decide +kernel)) rows
theorem safe : machine.Safe := Platform.Linked.safe checked
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 6291456 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 6291456) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = ((((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 4294967296).setIfInBounds 1 4294967298).setIfInBounds 2
  4294967312).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 8192#64 := rfl
theorem x0 : arg 64 start 0 = BitVec.ofNat 64 4294967296 := rfl
theorem x1 : arg 64 start 1 = BitVec.ofNat 64 4294967298 := rfl
theorem x2 : arg 64 start 2 = BitVec.ofNat 64 4294967312 := rfl
theorem readFirst : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 2 (0x0605#(2 * 8)) :=
  Platform.Linked.readElement (d := args) mapping 6291456#64 4294967296 2 0x0605#(2 * 8) rfl (by decide +kernel) (by decide +kernel)
theorem readSecond : ReadOK start (memory start) (BitVec.ofNat 64 4294967312) 2 (0x0807#(2 * 8)) :=
  Platform.Linked.readElement (d := args) mapping 6291456#64 4294967312 2 0x0807#(2 * 8) rfl (by decide +kernel) (by decide +kernel)
abbrev first : List (BitVec (1 * 8)) := bytesOf (n := 2) 0x0605#(2 * 8)
abbrev second : List (BitVec (1 * 8)) := bytesOf (n := 2) 0x0807#(2 * 8)
theorem givenFirst : ArrayGiven ⟨1, .reg 0, .endAt 1, .read⟩ machine start first := by
  have len : first.length = 2 := bytesOf_length _
  refine ⟨?_, ?_, Nat.mod_one _, fun _ => ⟨?_, ?_⟩, fun w => absurd rfl w⟩
  · show arg 64 start 1 = arg 64 start 0 + BitVec.ofNat 64 (1 * first.length)
    rw [x0, x1, len]; decide
  · show (arg 64 start 0).toNat + 1 * first.length ≤ 2^55
    rw [x0, len]; decide
  · show Access.ReadGrant start (arg 64 start 0) (1 * first.length)
    rw [x0, len]; exact grant_of_read readFirst
  · show StoreLoop.Words (memory start) (arg 64 start 0) 1 first
    rw [x0]; exact words_of_read readFirst
theorem givenSecond : ArrayGiven ⟨1, .reg 2, .asMany 0 1 1, .read⟩ machine start second := by
  have len : second.length = 2 := bytesOf_length _
  refine ⟨?_, ?_, Nat.mod_one _, fun _ => ⟨?_, ?_⟩, fun w => absurd rfl w⟩
  · show ((arg 64 start 1).toNat - (arg 64 start 0).toNat) / 1 = second.length
    rw [x0, x1, len]; decide
  · show (arg 64 start 2).toNat + 1 * second.length ≤ 2^55
    rw [x2, len]; decide
  · show Access.ReadGrant start (arg 64 start 2) (1 * second.length)
    rw [x2, len]; exact grant_of_read readSecond
  · show StoreLoop.Words (memory start) (arg 64 start 2) 1 second
    rw [x2]; exact words_of_read readSecond
end Example

/-- From ANY start state that meets the premises: nothing about the example is unfolded here. -/
theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} {xs ys : List (BitVec (1 * 8))} (loaded : Layout.Placed plan E code.pc code.text code.width)
    (safe : E.Safe) (det : CodeDet E.code) (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (g1 : ArrayGiven ⟨1, .reg 0, .endAt 1, .read⟩ E s xs) (g2 : ArrayGiven ⟨1, .reg 2, .asMany 0 1 1, .read⟩ E s ys) (sp : s.regs.SP_EL0 = 8192#64)
    (lx : xs.length = 2) (ly : ys.length = 2) (x0 : arg 64 s 0 = BitVec.ofNat 64 4294967296) (x2 : arg 64 s 2 = BitVec.ofNat 64 4294967312) :
    Satisfiable code [] [] arrays [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 := by
  have high0 : 2^32 ≤ (arg 64 s 0).toNat := by rw [x0]; decide
  have high2 : 2^32 ≤ (arg 64 s 2).toNat := by rw [x2]; decide
  have apart : Versions.Apart (arg 64 s 0) (1 * xs.length) (arg 64 s 2) (1 * ys.length) := by
    rw [x0, x2, lx, ly]
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
  refine ⟨plan, E, s, (), (xs, ys, ()), ?_⟩
  intro n data
  refine ⟨loaded, safe, det, at0, low, link, (fun _ h => nomatch h), trivial, ⟨g1, g2, trivial⟩, trivial, ?_,
    fun h => absurd rfl h, rfl, ?_, ?_, ?_, ?_⟩
  · rw [sp]; decide
  · intro a mem
    have mem : a ∈ [(⟨false, arg 64 s 0, 1 * xs.length⟩ : Area), ⟨false, arg 64 s 2, 1 * ys.length⟩] := mem
    rcases List.mem_cons.1 mem with rfl | mem
    · show 0 < 1 * xs.length; omega
    · obtain rfl := List.mem_singleton.1 mem
      show 0 < 1 * ys.length; omega
  · intro i j hi hj lt
    have three : j < 3 := hj
    rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
    · exact Or.inl ⟨rfl, rfl⟩
  · intro i j hi hj lt
    have three : j < 3 := hj
    rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
    · exact Or.inr (Or.inl apart)
  · refine ⟨fun a mem => ?_, ?_, fun _ => ?_, fun _ => ?_, trivial⟩
    · have mem : a ∈ [(⟨false, arg 64 s 0, 1 * xs.length⟩ : Area), ⟨false, arg 64 s 2, 1 * ys.length⟩] := mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact high0
      · obtain rfl := List.mem_singleton.1 mem
        exact high2
    · show 1 * xs.length + (1 * ys.length + 0) < 2^32; omega
    · show 2 ≤ xs.length; omega
    · show 2 ≤ ys.length; omega
theorem satisfiable : Satisfiable code [] [] arrays [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 :=
  satisfiable_of Example.loadedHere Example.safe (Platform.Linked.det Example.checked) Example.entered Example.stopLow Example.link
    Example.givenFirst Example.givenSecond Example.stackPointer (bytesOf_length _) (bytesOf_length _) Example.x0 Example.x2

theorem certified : Certified code [] [] arrays [] [] false 1 (.bits 0 0 64) [] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0
    (some fun _ _ _ => 2) value where
  sound := sound
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := satisfiable
  works := works
end Count

/-! ## 4. `anywhere`: the sum of two numbers at any address
`struct { uint64_t v[2]; } __attribute__((packed));   uint64_t sum(const void *p)`: `v[0] + v[1]`. The example call has the odd address 2^32 + 1. -/
namespace Sum
def ops : Nat → Listing.Op
  | 0 => .ldrU ⟨1, 0, 0, 8⟩                -- ldr x8, [x0]
  | 1 => .ldrU ⟨1, 1, 0, 9⟩                -- ldr x9, [x0, #8]
  | 2 => .addShift ⟨1, 0, 9, 0, 8, 0⟩      -- add x0, x8, x9
  | _ => .ret ⟨30⟩
def code : Code := codeOf 4 ops
theorem words : (List.range 4).map code.text.words = [0xf9400008, 0xf9400409, 0x8b090100, 0xd65f03c0] := by decide +kernel
theorem rows : Layout.rowsOK code.text code.width = true := by decide +kernel
abbrev table : ArrayArg := ⟨1, .reg 0, .anywhere 2, .read⟩
/-- The author's model: the sum of the numbers in the table. -/
def total (xs : List (BitVec (8 * 8))) : BitVec 64 := xs.foldl (fun (sum x : BitVec 64) => sum + x) 0
abbrev value : State → Ins [] → Rows [table] → (Answer.bits 0 0 64).Value × Outs [] × Results [table] :=
  fun _ _ ys => (total (words8 ys.1), (), ((), ()))
theorem sound : Works.headerSound [] [table] [] [] 10 (.bits 0 0 64) [] 0 = true := by decide +kernel
/-- The old check refuses this listing: both loads state alignment 1. -/
theorem aligned : (alignedFor [table] code && ([] : List Code).all Code.aligned) = true ∧ code.aligned = false := by decide +kernel

/-- Number `i` of the table. -/
abbrev entry (xs : List (BitVec (1 * 8))) (i : Nat) : BitVec 64 := Versions.pack (fun j => xs.getD (8 * i + j) 0) 8
theorem total_two {xs : List (BitVec (1 * 8))} (len : xs.length = 16) : total (words8 xs) = entry xs 0 + entry xs 1 := by
  have e : words8 xs = [entry xs 0, entry xs 1] := by
    rw [words8, len]
    rfl
  rw [e]
  exact congrArg (· + entry xs 1) (BitVec.zero_add (entry xs 0))

open IsaWitness.Forms.Impl.LdstKit in
def after0 (t : StateSnap) (d0 : BitVec 64) : StateSnap := ⟨t.g.setIfInBounds 8 (loadVal 64 64 false (Sail.BitVec.castWidth d0)), t.sp, t.fl, t.V⟩
open IsaWitness.Forms.Impl.LdstKit in
def after1 (t : StateSnap) (d0 d1 : BitVec 64) : StateSnap :=
  ⟨(after0 t d0).g.setIfInBounds 9 (loadVal 64 64 false (Sail.BitVec.castWidth d1)), t.sp, t.fl, t.V⟩
def after2 (t : StateSnap) (d0 d1 : BitVec 64) : StateSnap :=
  ⟨(after1 t d0 d1).g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 9, 0, 8, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after1 t d0 d1).g)).1, t.sp, t.fl, t.V⟩

theorem body {plan : AccessPlan} {E : Env} (l : Layout.Placed plan E code.pc code.text code.width) (good : E.Safe) (det : CodeDet E.code) (s : State)
    (P : BitVec 64 → Prop) (t : StateSnap) (p d0 d1 : BitVec 64) (base0 : baseOf t.g t.sp 0 = p) (base1 : baseOf (after0 t d0).g (after0 t d0).sp 0 = p)
    (span0 : SpanAt P (p + BitVec.ofNat 64 0) 8 1) (read0 : ReadOK s t.V (p + BitVec.ofNat 64 0) 8 d0)
    (span1 : SpanAt P (p + BitVec.ofNat 64 8) 8 1) (read1 : ReadOK s t.V (p + BitVec.ofNat 64 8) 8 d1) :
    RecordedContractN plan E P 3 (Layout.pc code.pc code.text 0) (Layout.pc code.pc code.text 3) (atSnap s t) (atSnap s (after2 t d0 d1)) := by
  intro u cur snap
  -- ldr x8, [x0]. The rule for the step asks nothing about the alignment; the record says 1.
  have step0 := stepLdrUNormalTimed good det (s₀ := s) (g := t.g) (sp := t.sp) (fl := t.fl) (V := t.V) (b := p + BitVec.ofNat 64 0) ⟨1, 0, 0, 8⟩ d0
    (l.code 0 (by decide)) (l.code 1 (by decide)) (continues_of_ok (by decide +kernel)) (by decide +kernel)
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl (by decide)
    (addr_eq base0 (by decide +kernel : LoadStore.LdrImmU.offset ⟨1, 0, 0, 8⟩ = BitVec.ofNat 64 0))
    (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) read0
  have rec0 := ByteAccess.recordAt (scope := P) (s := s) (a := t) (z := after0 t d0) (rn := 0) (ix := none) (wr := false) (size := 8)
    (off := BitVec.ofInt 64 0) (b := p + BitVec.ofNat 64 0) (l.planAt 0 (by decide)) det (l.code 0 (by decide))
    (continues_of_ok (by decide +kernel)) (by decide +kernel) rfl (addr_eq base0 (by decide : BitVec.ofInt 64 0 = BitVec.ofNat 64 0))
    (fun h => absurd h (by decide)) (by decide) span0 ⟨rfl, d0, read0⟩ step0
  obtain ⟨v0, r0, a0, s0, h0⟩ := rec0 u cur snap
  -- ldr x9, [x0, #8]
  have step1 := stepLdrUNormalTimed good det (s₀ := s) (g := (after0 t d0).g) (sp := (after0 t d0).sp) (fl := (after0 t d0).fl) (V := (after0 t d0).V)
    (b := p + BitVec.ofNat 64 8) ⟨1, 1, 0, 9⟩ d1
    (l.code 1 (by decide)) (l.code 2 (by decide)) (continues_of_ok (by decide +kernel)) (by decide +kernel)
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl (by decide)
    (addr_eq base1 (by decide +kernel : LoadStore.LdrImmU.offset ⟨1, 1, 0, 9⟩ = BitVec.ofNat 64 8))
    (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) read1
  have rec1 := ByteAccess.recordAt (scope := P) (s := s) (a := after0 t d0) (z := after1 t d0 d1) (rn := 0) (ix := none) (wr := false) (size := 8)
    (off := BitVec.ofInt 64 8) (b := p + BitVec.ofNat 64 8) (l.planAt 1 (by decide)) det (l.code 1 (by decide))
    (continues_of_ok (by decide +kernel)) (by decide +kernel) rfl (addr_eq base1 (by decide : BitVec.ofInt 64 8 = BitVec.ofNat 64 8))
    (fun h => absurd h (by decide)) (by decide) span1 ⟨rfl, d1, read1⟩ step1
  obtain ⟨v1, r1, a1, s1, h1⟩ := rec1 v0 a0 s0
  -- add x0, x8, x9
  have step2 := stepAddShiftTimed good det (s₀ := s) (g := (after1 t d0 d1).g) (sp := (after1 t d0 d1).sp) (fl := (after1 t d0 d1).fl)
    (V := (after1 t d0 d1).V) ⟨1, 0, 9, 0, 8, 0⟩ (l.code 2 (by decide)) (l.code 3 (by decide)) (continues_of_ok (by decide +kernel))
    (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v2, _, r2, a2, s2⟩ := step2 v1 a1 s1
  have h2 := Recorded.noData (P := P) r2 det a1 (op := code.text.op 2) (l.code 2 (by decide)) (l.planAt 2 (by decide))
    (by decide +kernel) (by decide +kernel) rfl
  exact ⟨v2, (r0.append r1).append r2, a2, s2, (h0.append h1).append h2⟩

abbrev all (s : State) (n : Nat) : List Area := [⟨true, below s 0, 0⟩, ⟨false, arg 64 s 0, 1 * n⟩]
theorem runs {plan : AccessPlan} {E : Env} {s : State} {xs : List (BitVec (1 * 8))} (l : Layout.Placed plan E code.pc code.text code.width) (good : E.Safe)
    (det : CodeDet E.code) (start : At E (Layout.pc code.pc code.text 0) s) (given : ArrayGiven table E s xs) (low : E.ret.toNat < 2^55)
    (link : s.regs.gpr[30] = E.ret) :
    ∃ t, Run E 4 s t ∧ Recorded plan E (InAreas (all s xs.length)) 4 s t ∧ t.regs._PC = E.ret ∧
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept 10 s g ∧ g[0] = total (words8 xs) := by
  have len : xs.length = 16 := given.count
  have mem : (⟨false, arg 64 s 0, 1 * xs.length⟩ : Area) ∈ all s xs.length := List.Mem.tail _ (List.Mem.head _)
  let t : StateSnap := ⟨s.regs.gpr, s.regs.SP_EL0, none, memory s⟩
  let z : StateSnap := after2 t (entry xs 0) (entry xs 1)
  have base1 : baseOf (after0 t (entry xs 0)).g (after0 t (entry xs 0)).sp 0 = arg 64 s 0 := by
    apply base_of
    show (s.regs.gpr.setIfInBounds 8 _)[0] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
  obtain ⟨u, ran, cur, snap, log⟩ := body l good det s (InAreas (all s xs.length)) t (arg 64 s 0) (entry xs 0) (entry xs 1) (base_of rfl) base1
    (given.span8 (i := 0) mem (by omega)) (given.load8 (i := 0) (Or.inl rfl) (by omega))
    (given.span8 (i := 1) mem (by omega)) (given.load8 (i := 1) (Or.inl rfl) (by omega)) s start (WriteGen.startSnap s)
  have kept : Kept 10 s z.g := by
    intro j hj from10
    show (((s.regs.gpr.setIfInBounds 8 _).setIfInBounds 9 _).setIfInBounds 0 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have x8 : (after1 t (entry xs 0) (entry xs 1)).g[8] = entry xs 0 := by
    show ((s.regs.gpr.setIfInBounds 8 _).setIfInBounds 9 _)[8] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
    exact Transfer.loadX (entry xs 0)
  have x9 : (after1 t (entry xs 0) (entry xs 1)).g[9] = entry xs 1 := by
    show ((s.regs.gpr.setIfInBounds 8 _).setIfInBounds 9 _)[9] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_self]
    exact Transfer.loadX (entry xs 1)
  have sum := Scalar.addLslX (after1 t (entry xs 0) (entry xs 1)).g 9 8 0 0 (by decide) (by decide)
  have value : z.g[0] = total (words8 xs) := by
    rw [total_two len]
    show ((after1 t (entry xs 0) (entry xs 1)).g.setIfInBounds 0 _)[0] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_self]
    refine sum.trans ?_
    show (after1 t (entry xs 0) (entry xs 1)).g[8] + ((after1 t (entry xs 0) (entry xs 1)).g[9] <<< (0 : Nat)) = _
    rw [BitVec.shiftLeft_zero, x8, x9]
  exact Finish.atRet (i := 3) (k := 3) (steps := 4) (out := z) l good det (by decide +kernel) ran cur snap log low link
    (kept 30 (by decide) (by decide)) (fun _ h => ⟨_, h, kept, value⟩) rfl

theorem works : Works code [] [] [table] [] [] false 10 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 0) (some fun _ _ _ => 4) value := by
  intro plan E s loaded good det start _ _ _ ys sup _ n all _ _ low link
  obtain ⟨us, u⟩ := ys
  obtain ⟨given, _⟩ := sup
  obtain ⟨t, ran, log, pc, g, st, kept, val⟩ := runs (xs := us) loaded good det start given low link
  exact ⟨t, ran, log, pc, g, memory s, st, kept, val, fun _ h => absurd h List.not_mem_nil, OthersUnchanged.start s _, trivial, trivial, trivial⟩

/-! One call: 16 bytes at 2^32 + 1. -/
namespace Example
abbrev data : BitVec (16 * 8) := 0x1f1e1d1c1b1a19180706050403020100#(16 * 8)
def page (i : Nat) : BitVec 8 :=
  if 6291456 ≤ i ∧ i < 6291472 then (0xd65f03c08b090100f9400409f9400008#128).extractLsb' (8 * (i - 6291456)) 8 else
  if 4294967297 ≤ i ∧ i < 4294967313 then data.extractLsb' (8 * (i - 4294967297)) 8 else 0
def sites : List Nat := [6291456, 6291460, 6291464, 6291468]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967297 []
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 4294967297).setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 6291456#64
abbrev machine : Env := Platform.Linked.imageEnv page sites stopPC
def accessPlan : AccessPlan := Layout.plan (fun _ => code.pc) (fun _ => code.width) [code.text]

theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem loadedHere : Layout.Placed accessPlan machine code.pc code.text code.width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => code.width) (ts := [code.text]) (t := code.text) (by decide +kernel) (List.Mem.head _)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := code.text.words)
      (count := code.text.count) (ret := stopPC) (by decide +kernel)) rows
theorem safe : machine.Safe := Platform.Linked.safe checked
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 6291456 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 6291456) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 4294967297).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 8192#64 := rfl
theorem x0 : arg 64 start 0 = BitVec.ofNat 64 4294967297 := rfl
theorem readAll : ReadOK start (memory start) (BitVec.ofNat 64 4294967297) 16 data :=
  Platform.Linked.readElement (d := args) mapping 6291456#64 4294967297 16 data rfl (by decide +kernel) (by decide +kernel)
abbrev contents : List (BitVec (1 * 8)) := bytesOf (n := 16) data
theorem given : ArrayGiven table machine start contents := by
  have len : contents.length = 16 := bytesOf_length _
  refine ⟨len, ?_, Nat.mod_one _, fun _ => ⟨?_, ?_⟩, fun w => absurd rfl w⟩
  · show (arg 64 start 0).toNat + 1 * contents.length ≤ 2^55
    rw [x0, len]; decide
  · show Access.ReadGrant start (arg 64 start 0) (1 * contents.length)
    rw [x0, len]; exact grant_of_read readAll
  · show StoreLoop.Words (memory start) (arg 64 start 0) 1 contents
    rw [x0]; exact words_of_read readAll
/-- The model at this call, as a check of the byte order. -/
theorem result : words8 contents = [0x0706050403020100#64, 0x1f1e1d1c1b1a1918#64] := by decide +kernel
end Example

theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} {xs : List (BitVec (1 * 8))} (loaded : Layout.Placed plan E code.pc code.text code.width)
    (safe : E.Safe) (det : CodeDet E.code) (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (given : ArrayGiven table E s xs) (sp : s.regs.SP_EL0 = 8192#64) (high : 2^32 ≤ (arg 64 s 0).toNat) :
    Satisfiable code [] [] [table] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 := by
  have len : xs.length = 16 := given.count
  refine ⟨plan, E, s, (), (xs, ()), ?_⟩
  intro n data
  refine ⟨loaded, safe, det, at0, low, link, (fun _ h => nomatch h), trivial, ⟨given, trivial⟩, trivial, ?_,
    fun h => absurd rfl h, rfl, ?_, ?_, ?_, ?_⟩
  · rw [sp]; decide
  · intro a mem
    have one : a ∈ [(⟨false, arg 64 s 0, 1 * xs.length⟩ : Area)] := mem
    obtain rfl := List.mem_singleton.1 one
    show 0 < 1 * xs.length; omega
  · intro i j hi hj lt
    have two : j < 2 := hj
    obtain rfl : i = 0 := by omega
    exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
  · intro i j hi hj lt
    have two : j < 2 := hj
    obtain rfl : i = 0 := by omega
    exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
  · refine ⟨fun a mem => ?_, ?_, fun _ => ?_, trivial⟩
    · have one : a ∈ [(⟨false, arg 64 s 0, 1 * xs.length⟩ : Area)] := mem
      obtain rfl := List.mem_singleton.1 one
      exact high
    · show 1 * xs.length + 0 < 2^32; omega
    · show 2 ≤ xs.length; omega
theorem satisfiable : Satisfiable code [] [] [table] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 :=
  satisfiable_of Example.loadedHere Example.safe (Platform.Linked.det Example.checked) Example.entered Example.stopLow Example.link
    Example.given Example.stackPointer (by rw [Example.x0]; decide)

theorem certified : Certified code [] [] [table] [] [] false 10 (.bits 0 0 64) [] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0
    (some fun _ _ _ => 4) value where
  sound := sound
  aligned := aligned.1
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := satisfiable
  works := works
end Sum

end CertiFFI.Card.Entry.CallSafety.Claim.Memory.LengthDemo
end
