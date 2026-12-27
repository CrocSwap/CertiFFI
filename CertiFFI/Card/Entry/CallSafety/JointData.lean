/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointMany

/-! The contents of WRITTEN ARRAYS at a cut. `DataAll` is `CutAll` that also says what each array of `arrays` holds now: the arrays of the caller's
header that somebody writes. An array that is only read needs no place here, its bytes are as at the call.
The elements `ys` are a parameter of the cut, like the contents of the structs. So the head of a loop can say "the first i elements are new, the rest old"
as one list. The number of elements is that of the call (`zs`) and never changes.
`DataAll` is no new kind of cut: the arrays stand beside the facts about registers, so every lemma about `CutAll` applies. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Release.Export.KitMem (Untagged)
open Claim (Code Loaded only arg)
open Claim.Memory PathCall
set_option autoImplicit false

/-- In `V` each array holds its elements `ys`, as many as it had at the call (`zs`). -/
def NowData (s : State) (V : Bytes) : (arrays : List ArrayArg) → (zs ys : Rows arrays) → Prop
  | [], _, _ => True
  | a :: arrays, zs, ys => ArrayHolds s a V zs.1.length ys.1 ∧ NowData s V arrays zs.2 ys.2

/-- `CutAll` with the contents of the written arrays. -/
abbrev DataAll (E : Env) (s : State) (bs : List Block) (arrays : List ArrayArg) (zs : Rows arrays) (mine : List Area) (pc : BitVec 64)
    (xs : AllContents bs) (ys : Rows arrays) (Regs : StateSnap → Prop) (u : State) : Prop :=
  CutAll E s bs mine pc xs (fun out => NowData s out.V arrays zs ys ∧ Regs out) u

variable {plan : AccessPlan} {E : Env} {base target pc next : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i F N most kept : Nat}
  {f : Code} {reaches fs : List Code} {s u v : State} {out w : StateSnap} {rest mine : List Area} {bs cs : List Block} {arrays given : List ArrayArg}
  {inputs : List RegBits} {answer : Answer} {results : List RegBits} {Regs : StateSnap → Prop} {V U : Bytes}

theorem DataAll.forget {zs ys : Rows arrays} {xs : AllContents bs} (h : DataAll E s bs arrays zs mine pc xs ys Regs u) :
    CutAll E s bs mine pc xs Regs u := by
  obtain ⟨out, k, cursor, run, snap, now, rest, regs⟩ := h
  exact ⟨out, k, cursor, run, snap, now, rest, regs.2⟩

/-- Without a written array both are the same. -/
theorem data_none {xs : AllContents bs} : DataAll E s bs [] () mine pc xs () Regs u ↔ CutAll E s bs mine pc xs Regs u :=
  ⟨DataAll.forget, fun ⟨out, k, cursor, run, snap, now, rest, regs⟩ => ⟨out, k, cursor, run, snap, now, rest, trivial, regs⟩⟩

/-! ## One store -/
section
variable {a : ArrayArg} {n : Nat} {ys : List (BitVec (a.size * 8))} {b : Block}

/-- A store into the caller's area number `k` leaves an array alone that is another area `j` of the claim. For `ArrayHolds` of each other array, whether the
store goes to a struct, to another array or to the caller's own frame (`k = 0`). -/
theorem rowStays {j k off size : Nat} {c : Area} (row : ArrayHolds s a V n ys) (sep : ApartAll [] mine) (from' : mine[k]? = some c) (ne : k ≠ j)
    (wr : c.written = true) (at' : mine[j]? = some ⟨a.use.writes, a.place.address s, a.size * n⟩) (low : c.start.toNat + c.size ≤ 2^55)
    (low' : (a.place.address s).toNat + a.size * n ≤ 2^55) (fit : off + size ≤ c.size)
    (eff : Versions.Effect V U (c.start + BitVec.ofNat 64 off) size) : ArrayHolds s a U n ys := by
  obtain ⟨hk, from'⟩ := List.getElem?_eq_some_iff.mp from'
  obtain ⟨hj, at'⟩ := List.getElem?_eq_some_iff.mp at'
  subst from'
  have far := sep.store hk hj ne wr (fun _ => ⟨List.not_mem_nil, List.not_mem_nil⟩) low (by rw [at']; exact low') fit
  rw [at'] at far
  exact row.away eff far

/-- The same for a struct. -/
theorem structStays {j k off size : Nat} {c : Area} {x : Contents b.parts} (now : BlockHolds s b V x) (sep : ApartAll [] mine) (from' : mine[k]? = some c)
    (ne : k ≠ j) (wr : c.written = true) (at' : mine[j]? = some (areaOf s b)) (low : c.start.toNat + c.size ≤ 2^55)
    (low' : (b.base s).toNat + b.size ≤ 2^55) (fit : off + size ≤ c.size) (inside : Inside b.size b.parts)
    (eff : Versions.Effect V U (c.start + BitVec.ofNat 64 off) size) : BlockHolds s b U x := by
  obtain ⟨hk, from'⟩ := List.getElem?_eq_some_iff.mp from'
  obtain ⟨hj, at'⟩ := List.getElem?_eq_some_iff.mp at'
  subst from'
  have far := sep.store hk hj ne wr (fun _ => ⟨List.not_mem_nil, List.not_mem_nil⟩) low (by rw [at']; exact low') fit
  rw [at'] at far
  exact now.away eff far inside

/-- A store of the number `v` into element `i`. `U` is the memory that the store step gives; the second part is for `OthersUnchanged` of the cut. -/
theorem rowStore {k i : Nat} {p : BitVec 64} {d v : BitVec (a.size * 8)} (row : ArrayHolds s a V n ys) (others : OthersUnchanged s mine V)
    (addr : p = a.place.address s + BitVec.ofNat 64 (a.size * i)) (data : d = v) (at' : mine[k]? = some ⟨true, a.place.address s, a.size * n⟩)
    (low : (a.place.address s).toNat + a.size * n ≤ 2^55) (index : i < n) (size : a.size ≤ 2 ^ 64) :
    ArrayHolds s a (patch V p a.size (fun j => d.extractLsb' (8 * j) 8)) n (ys.set i v) ∧
      OthersUnchanged s mine (patch V p a.size (fun j => d.extractLsb' (8 * j) 8)) ∧
      Versions.Effect V (patch V p a.size (fun j => d.extractLsb' (8 * j) 8)) (a.place.address s + BitVec.ofNat 64 (a.size * i)) a.size := by
  subst addr
  obtain ⟨hk, at'⟩ := List.getElem?_eq_some_iff.mp at'
  have eff := Versions.Effect.ofWord V (a.place.address s + BitVec.ofNat 64 (a.size * i)) a.size d
  have fit : a.size * i + a.size ≤ a.size * n := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left a.size (show i + 1 ≤ n from index)
  exact ⟨row.store low index eff (stored_view V _ a.size data size), others.store (List.mem_of_getElem at') rfl fit eff, eff⟩
end

/-! ## Handing an array on -/

theorem wordsCarry {p : BitVec 64} {k : Nat} {xs : List (BitVec (k * 8))} (h : StoreLoop.Words V p k xs)
    (same : Versions.SameOn V U p (k * xs.length)) : StoreLoop.Words U p k xs := by
  intro i hi
  have fit : k * i + k ≤ k * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hi
  have now := (h.get hi).carry (same.slice (k * i) k fit)
  simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using now

/-- What the callee's header asks of the number of elements, for the lengths that a call can have here. -/
def Counts (len : Length) (size : Nat) (v : State) (p : BitVec 64) (n : Nat) : Prop :=
  match len with
  | .fixed k => n = k
  | .reg r => (arg 64 v r).toNat = n
  | .endAt r => arg 64 v r = p + BitVec.ofNat 64 (size * n)
  | _ => False

/-- The caller's array `a`, handed on whole in x`r` as the callee's array `c`. -/
structure HandRow (E : Env) (s : State) (rest : List Area) (Regs : StateSnap → Prop) (a : ArrayArg) (r : Nat) (use : Use) (m : Nat)
    (zs : List (BitVec (a.size * 8))) : Prop where
  ne : r ≠ 30
  given : ArrayGiven a E s zs
  mine : a.use = .read ∨ a.use = .update
  may : use ≠ .read → a.use ≠ .read
  area : rest[m]? = some ⟨a.use.writes, a.place.address s, a.size * zs.length⟩
  reg : ∀ out, Regs out → Claim.reg 64 out.g r = a.place.address s

section
variable {a : ArrayArg} {r m : Nat} {len : Length} {use : Use} {zs ys : List (BitVec (a.size * 8))}

theorem HandRow.start (h : HandRow E s rest Regs a r use m zs) (known : Regs out) (enter : Entry E target pc s out v) :
    arg 64 v r = a.place.address s := (enter.argAt h.ne 64).trans (h.reg out known)

theorem HandRow.pass (h : HandRow E s rest Regs a r use m zs) (known : Regs out) (enter : Entry E target pc s out v)
    (row : ArrayHolds s a out.V zs.length ys) (count : Counts len a.size v (a.place.address s) ys.length) :
    ArrayGiven ⟨a.size, .reg r, len, use⟩ (only E fs next) v ys := by
  have start := h.start known enter
  have low := h.given.low
  obtain ⟨grant, _⟩ := h.given.read h.mine
  obtain ⟨same, words⟩ := row
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun writes => ?_⟩
  · cases len <;> first | exact count | exact count.elim | skip
    show arg 64 v _ = arg 64 v r + _
    rw [start]; exact count
  · show (arg 64 v r).toNat + a.size * ys.length ≤ _
    rw [start, same]; exact low
  · show (arg 64 v r).toNat % a.size = 0
    rw [start]; exact h.given.aligned
  · show Access.ReadGrant v (arg 64 v r) (a.size * ys.length)
    rw [start, same]
    refine grantAt enter grant.toNormal fun j hj => ?_
    have pos : 0 < a.size := Nat.pos_of_ne_zero fun z => by
      have none : a.size * zs.length = 0 := Nat.mul_eq_zero.mpr (Or.inl z)
      omega
    have index : j / a.size < ys.length := by rw [same]; exact Nat.div_lt_of_lt_mul hj
    have byte := words.get index (j % a.size) (Nat.mod_lt _ pos)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at byte
    rw [byte]; rfl
  · show StoreLoop.Words (Claim.memory v) (arg 64 v r) a.size ys
    rw [start]
    refine wordsCarry words fun j hj => enter.memoryAt (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)
    rw [same] at hj
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · show Access.WriteGrant _ v (arg 64 v r) (a.size * ys.length)
    rw [start, same]
    exact writeGrantAt enter (h.given.write (h.may writes))

theorem HandRow.within (h : HandRow E s rest Regs a r use m zs) (known : Regs out) (enter : Entry E target pc s out v)
    (same : ys.length = zs.length) : ∃ hm : m < rest.length, Within ⟨use.writes, arg 64 v r, a.size * ys.length⟩ rest[m] := by
  obtain ⟨hm, area⟩ := List.getElem?_eq_some_iff.mp h.area
  refine ⟨hm, ?_⟩
  rw [area, h.start known enter, same]
  refine ⟨fun wr => ?_, fun _ near => near⟩
  have wr : use.writes = true := wr
  have writes := h.may (by rintro rfl; exact absurd wr (by decide))
  show a.use.writes = true
  rcases h.mine with e | e
  · exact absurd e writes
  · rw [e]; rfl

/-- The array after a call that wrote it: it holds what the callee's model gives. `after` is the callee's part of `ArraysAfter`. -/
theorem HandRow.after (h : HandRow E s rest Regs a r use m zs) (known : Regs out) (enter : Entry E target pc s out v)
    (same : ys.length = zs.length) {new : List (BitVec (a.size * 8))} (eq : ∀ q, Untagged q → w.V q = V q)
    (after : new.length = ys.length ∧ StoreLoop.Words V (arg 64 v r) a.size new) : ArrayHolds s a w.V zs.length new := by
  obtain ⟨len, words⟩ := after
  have low := h.given.low
  rw [h.start known enter] at words
  refine ⟨len.trans same, wordsCarry words fun j hj => eq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)⟩
  rw [len, same] at hj
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega
end

/-- An array of the caller that the callee did not write: its whole area `m` is as before. -/
theorem rowKept {a : ArrayArg} {n m : Nat} {ys : List (BitVec (a.size * 8))} {wr : Bool} (row : ArrayHolds s a V n ys)
    (area : rest[m]? = some ⟨wr, a.place.address s, a.size * n⟩)
    (same : ∀ (hm : m < rest.length) q, Claim.bytes rest[m].start rest[m].size q → U q = V q) : ArrayHolds s a U n ys := by
  obtain ⟨hm, area⟩ := List.getElem?_eq_some_iff.mp area
  obtain ⟨len, words⟩ := row
  refine ⟨len, wordsCarry words fun j hj => same hm _ ?_⟩
  rw [area]
  exact ⟨j, by rw [← len]; exact hj, rfl⟩

/-- An array that nobody writes, at any later point: as at the call. `apart` from `clearUsed` or `clear`, as for `readNow`. -/
theorem rowRead {a : ArrayArg} {zs : List (BitVec (a.size * 8))} (given : ArrayGiven a E s zs) (use : a.use = .read) (others : OthersUnchanged s mine V)
    (apart : ∀ c ∈ mine, c.written = true → ∀ k < a.size * zs.length, ¬ Claim.bytes c.start c.size (a.place.address s + BitVec.ofNat 64 k)) :
    ArrayHolds s a V zs.length zs :=
  ⟨rfl, wordsCarry (given.read (Or.inl use)).2 fun k hk => others _ fun c m wr => apart c m wr k hk⟩

/-! ## The call -/

/-- One call, from cut to cut, where caller and callee may have structs and arrays. `ready` and `after` as in `callAllAt`; `after` also gets what the callee's
arrays hold, and shows the caller's arrays behind the call (`HandRow.after` for those written, `rowKept` for the others). -/
theorem callDataAll {more : List Area} {xs : AllContents bs} {zs ys : Rows arrays}
    {allowed : State → Ins cs → Rows given → Prop} {stack : State → Ins cs → Rows given → Nat}
    {value : State → Ins cs → Rows given → answer.Value × Outs cs × Results given}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (ret : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : ∀ out v, Regs out → OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      WorksAt more f reaches cs given inputs [] false kept answer results allowed stack none value plan (only E (f :: reaches) (Layout.pc base t i + 4#64)) v)
    (still : ∀ c ∈ more, c.written = false ∧ c ∈ rest) (saves : kept ≤ 30)
    (sep : ApartAll [] (⟨true, below s N, N⟩ :: rest)) (room : StackGiven N E s)
    (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0)
    (sp : ∀ out, Regs out → out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (xs' : Ins cs) (ys' : Rows given) (owner : Nat → Nat) (next : State → AllContents bs) (then' : State → Rows arrays)
    (ready : ∀ out v, Regs out → Now s out.V bs xs → NowData s out.V arrays zs ys → OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V →
      Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ((∀ w ∈ inputs, w.ok v.regs.gpr) ∧ allowed v xs' ys' ∧ stack v xs' ys' ≤ most ∧ stack v xs' ys' % 16 = 0) ∧
      (All (only E (f :: reaches) (Layout.pc base t i + 4#64)) v cs xs' ∧ Supply (only E (f :: reaches) (Layout.pc base t i + 4#64)) v given ys') ∧
      (∀ j (hj : j < (calleeData cs given v xs' ys').length),
        ∃ ho : owner j < rest.length, Within (calleeData cs given v xs' ys')[j] rest[owner j]) ∧
      ∀ a b (ha : a < (calleeData cs given v xs' ys').length) (hb : b < (calleeData cs given v xs' ys').length), a < b → owner a = owner b →
        ((calleeData cs given v xs' ys')[a].written = false ∧ (calleeData cs given v xs' ys')[b].written = false) ∨
        Versions.Apart (calleeData cs given v xs' ys')[a].start (calleeData cs given v xs' ys')[a].size
          (calleeData cs given v xs' ys')[b].start (calleeData cs given v xs' ys')[b].size)
    (after : ∀ (out : StateSnap) (v : State) (w : StateSnap) (V : Bytes), Regs out → Now s out.V bs xs → NowData s out.V arrays zs ys →
      Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ q, Untagged q → w.V q = V q) →
      BlocksAfter v V cs xs' (value v xs' ys').2.1 → ArraysAfter v V given ys' (value v xs' ys').2.2 →
      (∀ m (hm : m < rest.length) q, Claim.bytes rest[m].start rest[m].size q →
        (∀ j (hj : j < (calleeData cs given v xs' ys').length), owner j = m → (calleeData cs given v xs' ys')[j].written = true →
          ¬ Claim.bytes (calleeData cs given v xs' ys')[j].start (calleeData cs given v xs' ys')[j].size q) → w.V q = out.V q) →
      Now s w.V bs (next v) ∧ NowData s w.V arrays zs (then' v))
    (here : DataAll E s bs arrays zs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i) xs ys Regs u) :
    ∃ out v d n, Regs out ∧ Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧
      Recorded plan E (InAreas (⟨true, below s N, N⟩ :: rest)) n u d ∧
      DataAll E s bs arrays zs (⟨true, below s N, N⟩ :: rest) (Layout.pc base t i + 4#64) (next v) (then' v)
        (fun w => w.sp = out.sp ∧ answer.Holds v w.g (value v xs' ys').1 (lengths given ys') ∧ (∀ j (hj : j < 31), kept ≤ j → j ≠ 30 → w.g[j] = out.g[j]) ∧
          (∀ (ps : List Part) (y : Contents ps), Inside F ps → BlockHolds s (frame F ps) out.V y → BlockHolds s (frame F ps) w.V y) ∧
          ∀ q ∈ results, q.ok w.g) d ∧
      ∃ V, BlocksAfter v V cs xs' (value v xs' ys').2.1 := by
  obtain ⟨out, k, cursor, path, snap, now, others, rows, known⟩ := here
  obtain ⟨v, d, w, n, enter, run, log, atNext, all, seen, left, others', slots, same⟩ :=
    callBlocksAt (more := more) (F := F) (N := N) (most := most) (rest := rest) caller good det loaded live ok ret
      (fun v enter => cert out v known others enter) still saves cursor path snap others sep room fit whole lane (sp out known) xs' ys'
      (fun v enter => (ready out v known now rows others enter).1) (fun v enter => (ready out v known now rows others enter).2.1) owner
      (fun v enter => (ready out v known now rows others enter).2.2.1) (fun v enter => (ready out v known now rows others enter).2.2.2)
  obtain ⟨V, low, blocks, listed⟩ := left.written
  obtain ⟨now', rows'⟩ := after out v w V known now rows enter low blocks listed same
  exact ⟨out, v, d, n, known, enter, run, log, ⟨w, _, atNext, all, seen, now', others', rows',
    left.sp, left.result, (fun j hj le ne => left.saved j hj le ne (fun h => nomatch h)), slots, left.ranges⟩, V, blocks⟩

end CertiFFI.Card.Entry.CallSafety.Joint
end
