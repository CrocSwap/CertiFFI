/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointStack
public import CertiFFI.Card.Entry.CallSafety.JointPathAfter

/-! A call from any state of a caller that has several structs and arrays, and a frame. The callee has its own list of structs
and arrays. Each of them lies in ONE area of the caller, its owner: the whole of it, or a part. `mine` are the caller's areas:
its stack, then `rest`. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Versions (Apart SameOn wordView)
open IsaWitness.Release.Export.KitMem (Untagged)
open Claim (Code Loaded only)
open Claim.Memory Joint
set_option autoImplicit false

/-! ## Areas as sets of bytes -/

theorem apart_iff {p q : BitVec 64} {n m : Nat} :
    Apart p n q m ↔ ∀ i < m, ¬ Claim.bytes p n (q + BitVec.ofNat 64 i) := by
  constructor
  · rintro h i hi ⟨j, hj, e⟩
    have d := h i hi
    rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at d
    have := Nat.mod_le j (2^64)
    omega
  · intro h i hi
    refine Nat.le_of_not_lt fun near => h i hi ⟨_, near, ?_⟩
    generalize q + BitVec.ofNat 64 i = a
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
    have := a.isLt
    have := p.isLt
    omega

/-- Two different areas share no byte, if one of them is written. -/
theorem apart_bytes {all : List Area} (h : ApartAll [] all) {i j : Nat} (hi : i < all.length) (hj : j < all.length) (ne : i ≠ j)
    (written : all[i].written = true ∨ all[j].written = true) {q : BitVec 64} (a : Claim.bytes all[i].start all[i].size q)
    (b : Claim.bytes all[j].start all[j].size q) : False := by
  have main : ∀ {i j : Nat} (hi : i < all.length) (hj : j < all.length), i < j →
      (all[i].written = true ∨ all[j].written = true) → Claim.bytes all[i].start all[i].size q →
      Claim.bytes all[j].start all[j].size q → False := by
    intro i j hi hj lt written a b
    rcases h i j hi hj lt with ⟨x, y⟩ | sep | ⟨no, _⟩ | no
    · rcases written with w | w
      · rw [x] at w; exact absurd w (by decide)
      · rw [y] at w; exact absurd w (by decide)
    · obtain ⟨k, hk, rfl⟩ := b
      exact apart_iff.mp sep k hk a
    · exact absurd no List.not_mem_nil
    · exact absurd no List.not_mem_nil
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact main hi hj lt written a b
  · exact main hj hi gt written.symm b a

/-- `a` lies in `c`, and is written only if `c` is. -/
def Within (a c : Area) : Prop :=
  (a.written = true → c.written = true) ∧ ∀ q, Claim.bytes a.start a.size q → Claim.bytes c.start c.size q

/-- The callee's areas lie apart as its certificate asks: those with different owners because the caller's do, and `split` for
two with the same owner. -/
theorem calleeApart {mine all : List Area} (owner : Nat → Nat) (h : ApartAll [] mine)
    (owned : ∀ i (hi : i < all.length), ∃ ho : owner i < mine.length, Within all[i] mine[owner i])
    (split : ∀ i j (hi : i < all.length) (hj : j < all.length), i < j → owner i = owner j →
      (all[i].written = false ∧ all[j].written = false) ∨ Apart all[i].start all[i].size all[j].start all[j].size) :
    ApartAll [] all := by
  intro i j hi hj lt
  by_cases same : owner i = owner j
  · rcases split i j hi hj lt same with reads | sep
    · exact Or.inl reads
    · exact Or.inr (Or.inl sep)
  · obtain ⟨oi, wi, si⟩ := owned i hi
    obtain ⟨oj, wj, sj⟩ := owned j hj
    by_cases reads : all[i].written = false ∧ all[j].written = false
    · exact Or.inl reads
    · refine Or.inr (Or.inl (apart_iff.mpr fun k hk near => ?_))
      refine apart_bytes h oi oj same ?_ (si _ near) (sj _ ⟨k, hk, rfl⟩)
      cases ei : all[i].written
      · cases ej : all[j].written
        · exact absurd ⟨ei, ej⟩ reads
        · exact Or.inr (wj ej)
      · exact Or.inl (wi ei)

/-! ## The call -/

variable {plan : AccessPlan} {E : Env} {base target pc : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i k F N most : Nat}
  {f : Code} {reaches : List Code} {s u v : State} {out w : StateSnap} {rest : List Area}

/-- The data of the callee: its structs, then its arrays. Its stack is not in this list. -/
abbrev calleeData (blocks : List Block) (arrays : List ArrayArg) (v : State) (xs : Ins blocks) (ys : Rows arrays) : List Area :=
  areas v blocks xs ++ arrayAreas v arrays ys

/-- The owners with the stack in front: the callee's stack lies in the caller's. -/
def ownerAll (owner : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => owner j + 1

/-- The caller's frame lies in its lent stack bytes. -/
theorem frame_inside (room : StackGiven N E s) (fit : F ≤ N) {ps : List Part} {j : Nat} (hj : j < F) :
    Claim.bytes (below s N) N ((frame F ps).base s + BitVec.ofNat 64 j) := by
  refine ⟨N - F + j, by omega, ?_⟩
  have a := room.room
  have b := room.low
  show s.regs.SP_EL0 - BitVec.ofNat 64 F + _ = s.regs.SP_EL0 - BitVec.ofNat 64 N + _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## What the call step asks of the callee -/

/-- What a function gives in ONE state `s` at its entry: the body of `Works` there. `more` are areas that it reads beside its structs and
arrays, for example its constants; `[]` for `Works`. (Definition of fan-adrp, JointConst.lean.) -/
def WorksAt (more : List Area) (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat)
    (steps : Option (State → Ins blocks → Rows arrays → Nat))
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) (plan : AccessPlan) (E : Env) (s : State) : Prop :=
  Claim.Called f reaches plan E s <|
    (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    let n := stack s xs ys
    let all := ⟨true, below s n, n⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys ++ more)
    (n ≠ 0 → StackGiven n E s) → ApartAll meet all →
    Ended (steps.map fun k => k s xs ys) plan E s (InAreas all) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧
        answer.Holds s g (value s xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧ OthersUnchanged s all V ∧
        BlocksAfter s V blocks xs (value s xs ys).2.1 ∧ ArraysAfter s V arrays ys (value s xs ys).2.2

section
variable {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat}
  {answer : Answer} {results : List RegBits} {allowed : State → Ins blocks → Rows arrays → Prop}
  {stack : State → Ins blocks → Rows arrays → Nat} {steps : Option (State → Ins blocks → Rows arrays → Nat)}
  {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays} {more : List Area}

theorem worksAt (h : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value) :
    WorksAt [] f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value plan E s := by
  have h := h plan E s
  simpa only [WorksAt, List.append_nil] using h

/-- The areas in `more` are areas of the caller that nobody writes. So they lie apart from everything that the callee writes. -/
theorem apartMore {mine all : List Area} (h : ApartAll [] mine) (sep : ApartAll [] all) (covers : ∀ a ∈ all, ∃ c ∈ mine, Within a c)
    (still : ∀ c ∈ more, c.written = false ∧ c ∈ mine) : ApartAll [] (all ++ more) := by
  intro i j hi hj lt
  by_cases ej : j < all.length
  · have ei : i < all.length := Nat.lt_trans lt ej
    rw [List.getElem_append_left ei, List.getElem_append_left ej]
    exact sep i j ei ej lt
  · have ej : all.length ≤ j := Nat.le_of_not_lt ej
    have hj' : j - all.length < more.length := by rw [List.length_append] at hj; omega
    rw [List.getElem_append_right ej]
    obtain ⟨quiet, mem⟩ := still _ (List.getElem_mem hj')
    by_cases ei : i < all.length
    · rw [List.getElem_append_left ei]
      cases wr : all[i].written
      · exact Or.inl ⟨rfl, quiet⟩
      · refine Or.inr (Or.inl (apart_iff.mpr fun k hk near => ?_))
        obtain ⟨c, hc, wc, bytes⟩ := covers _ (List.getElem_mem ei)
        obtain ⟨m, hm, ec⟩ := List.getElem_of_mem hc
        obtain ⟨n, hn, en⟩ := List.getElem_of_mem mem
        have written : mine[m].written = true := by rw [ec]; exact wc wr
        refine apart_bytes h hm hn ?_ (Or.inl written) (by rw [ec]; exact bytes _ near) (by rw [en]; exact ⟨k, hk, rfl⟩)
        rintro rfl
        rw [en, quiet] at written
        exact absurd written (by decide)
    · have ei : all.length ≤ i := Nat.le_of_not_lt ei
      have hi' : i - all.length < more.length := by rw [List.length_append] at hi; omega
      rw [List.getElem_append_right ei]
      exact Or.inl ⟨(still _ (List.getElem_mem hi')).1, quiet⟩

/-- `callWorksSome` for a callee of which only the behaviour at this entry is known. -/
theorem callWorksAt {scope : BitVec 64 → Prop}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (cert : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → WorksAt more f reaches blocks arrays inputs meet free18 kept
      answer results allowed stack none value plan (only E (f :: reaches) (Layout.pc base t i + 4#64)) v)
    (saves : kept ≤ 30) (still : ∀ c ∈ more, c.written = false) (xs : Ins blocks) (ys : Rows arrays)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Supplied blocks arrays inputs meet allowed stack (only E (f :: reaches) (Layout.pc base t i + 4#64)) v xs ys ∧
      ApartAll meet (calleeAreas blocks arrays (stack v xs ys) v xs ys ++ more))
    (inside : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys ++ more) q → scope q) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E (n + 1) u d ∧ Recorded plan E scope (n + 1) u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) := by
  obtain ⟨v, d, n, enter, done, body, log, atNext⟩ :=
    callSome caller good det loaded live ok back cursor path snap (scope := scope)
      (Post := fun v z => ∃ g V, atState v g v.regs.SP_EL0 none V z ∧ KeptAbi free18 kept v g ∧
        answer.Holds v g (value v xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧
        OthersUnchanged v (calleeAreas blocks arrays (stack v xs ys) v xs ys) V ∧
        BlocksAfter v V blocks xs (value v xs ys).2.1 ∧ ArraysAfter v V arrays ys (value v xs ys).2.2) (by
      intro v enter low link
      obtain ⟨h, wide⟩ := given v enter
      obtain ⟨m, d, run, log, stop, g, V, last, saved, res, ranges, others, more'⟩ := cert v enter
        (Claim.only_loaded loaded) (Claim.only_safe good back) (Claim.only_det det) (Claim.only_at live enter.regs.cursor)
        h.numbers xs h.structs ys h.rows h.permitted h.lent wide low link
      refine ⟨m, d, run, log.widen (inside v enter), stop, g, V, last, saved, res, ranges, fun q far => others q fun a mem written => ?_, more'⟩
      rcases List.mem_append.mp (show a ∈ calleeAreas blocks arrays (stack v xs ys) v xs ys ++ more from mem) with mem | mem
      · exact far a mem written
      · exact absurd ((still a mem).symm.trans written) (by decide))
  obtain ⟨w, after, left⟩ := Left.ofEnd enter rfl saves done
  exact ⟨v, d, w, n, enter, body, log, atNext, after, left⟩
end

/-- BL, callee, RET. `owner i` is the place in `rest` of the caller's area in which the callee's data area `i` lies.
Afterwards: `Left` (result, registers, the callee's own view of its structs); nothing outside the caller's areas has changed; the
slots of the caller's frame are as before; and each byte of a caller's area that lies in no WRITTEN area of the callee is as before.
For the structs that were handed on, use `updatedPart` or `updated`. The callee is known at this entry only, and may read areas `more` of the
caller that nobody writes. -/
theorem callBlocksAt {more : List Area} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool} {kept : Nat}
    {answer : Answer} {results : List RegBits} {allowed : State → Ins blocks → Rows arrays → Prop}
    {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → WorksAt more f reaches blocks arrays inputs [] free18 kept
      answer results allowed stack none value plan (only E (f :: reaches) (Layout.pc base t i + 4#64)) v)
    (still : ∀ c ∈ more, c.written = false ∧ c ∈ rest) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (now : OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V) (apart : ApartAll [] (⟨true, below s N, N⟩ :: rest))
    (room : StackGiven N E s) (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0)
    (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      All (only E (f :: reaches) (Layout.pc base t i + 4#64)) v blocks xs ∧
      Supply (only E (f :: reaches) (Layout.pc base t i + 4#64)) v arrays ys)
    (owner : Nat → Nat)
    (owned : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ∀ j (hj : j < (calleeData blocks arrays v xs ys).length),
        ∃ ho : owner j < rest.length, Within (calleeData blocks arrays v xs ys)[j] rest[owner j])
    (split : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ∀ a b (ha : a < (calleeData blocks arrays v xs ys).length) (hb : b < (calleeData blocks arrays v xs ys).length),
        a < b → owner a = owner b →
        ((calleeData blocks arrays v xs ys)[a].written = false ∧ (calleeData blocks arrays v xs ys)[b].written = false) ∨
        Apart (calleeData blocks arrays v xs ys)[a].start (calleeData blocks arrays v xs ys)[a].size
          (calleeData blocks arrays v xs ys)[b].start (calleeData blocks arrays v xs ys)[b].size) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas (⟨true, below s N, N⟩ :: rest)) n u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ Run E (k + n) s d ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) ∧
      OthersUnchanged s (⟨true, below s N, N⟩ :: rest) w.V ∧
      (∀ (ps : List Part) (y : Contents ps), Inside F ps → BlockHolds s (frame F ps) out.V y → BlockHolds s (frame F ps) w.V y) ∧
      ∀ m (hm : m < rest.length) q, Claim.bytes rest[m].start rest[m].size q →
        (∀ j (hj : j < (calleeData blocks arrays v xs ys).length), owner j = m → (calleeData blocks arrays v xs ys)[j].written = true →
          ¬ Claim.bytes (calleeData blocks arrays v xs ys)[j].start (calleeData blocks arrays v xs ys)[j].size q) →
        w.V q = out.V q := by
  have spv (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 F := enter.regs.sp.trans sp
  -- The owner of every area of the callee, its stack included.
  have all (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      ∀ j (hj : j < (calleeAreas blocks arrays (stack v xs ys) v xs ys).length),
        ∃ ho : ownerAll owner j < ((⟨true, below s N, N⟩ : Area) :: rest).length,
          Within (calleeAreas blocks arrays (stack v xs ys) v xs ys)[j]
            ((⟨true, below s N, N⟩ : Area) :: rest)[ownerAll owner j] := by
    intro j hj
    obtain ⟨_, _, small, _⟩ := numbers v enter
    cases j with
    | zero => exact ⟨Nat.succ_pos _, fun _ => rfl, fun q h => lent_inside room (by omega) (spv v enter) h⟩
    | succ j =>
      obtain ⟨ho, within⟩ := owned v enter j (Nat.lt_of_succ_lt_succ hj)
      exact ⟨Nat.succ_lt_succ ho, within⟩
  have covers (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) (a : Area)
      (mem : a ∈ calleeAreas blocks arrays (stack v xs ys) v xs ys) :
      ∃ c ∈ (⟨true, below s N, N⟩ : Area) :: rest, Within a c := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨ho, within⟩ := all v enter j hj
    exact ⟨_, List.getElem_mem ho, within⟩
  have supplied (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      Supplied blocks arrays inputs [] allowed stack (only E (f :: reaches) (Layout.pc base t i + 4#64)) v xs ys := by
    obtain ⟨regs, may, small, part⟩ := numbers v enter
    obtain ⟨structs, rows⟩ := given v enter
    refine ⟨regs, structs, rows, may, fun _ => lend enter room (by omega) whole part lane sp, ?_⟩
    refine calleeApart (ownerAll owner) apart (all v enter) fun a b ha hb lt same => ?_
    cases b with
    | zero => exact absurd lt (Nat.not_lt_zero _)
    | succ b =>
      cases a with
      | zero => exact absurd same (Nat.succ_ne_zero _).symm
      | succ a =>
        exact split v enter a b (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) (Nat.lt_of_succ_lt_succ lt)
          (Nat.succ.inj same)
  obtain ⟨v, d, w, n, enter, run, log, next, seen, left⟩ :=
    callWorksAt (scope := InAreas (⟨true, below s N, N⟩ :: rest)) caller good det loaded live ok back cursor path snap cert saves
      (fun c mem => (still c mem).1) xs ys (fun v enter => ⟨supplied v enter, apartMore apart (supplied v enter).apart (covers v enter)
        fun c mem => ⟨(still c mem).1, List.mem_cons_of_mem _ (still c mem).2⟩⟩) (fun v enter q ⟨a, mem, h⟩ => by
        rcases List.mem_append.mp mem with mem | mem
        case inr => exact ⟨a, List.mem_cons_of_mem _ (still a mem).2, h⟩
        obtain ⟨c, hc, within⟩ := covers v enter a mem
        exact ⟨c, hc, within.2 q h⟩)
  have small := (numbers v enter).2.2.1
  refine ⟨v, d, w, _, enter, run, log, next, path.append run, seen, left, ?_, ?_, ?_⟩
  · refine outside now left.others fun a mem written q h => ?_
    obtain ⟨c, hc, within⟩ := covers v enter a mem
    exact ⟨c, hc, within.1 written, within.2 q h⟩
  · intro ps y fits slots
    refine frame_call slots fits room (by omega) (spv v enter) left.others fun a mem written j hj near => ?_
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨ho, within⟩ := owned v enter m hm
    exact apart_bytes apart (i := 0) (j := owner m + 1) (Nat.succ_pos _) (Nat.succ_lt_succ ho) (Nat.succ_ne_zero _).symm (Or.inl rfl)
      (frame_inside room (by omega) hj) (within.2 _ near)
  · intro m hm q here far
    refine left.others q fun a mem written near => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact apart_bytes apart (i := 0) (j := m + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hm) (Nat.succ_ne_zero _).symm (Or.inl rfl)
        (lent_inside room (by omega) (spv v enter) near) here
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨ho, within⟩ := owned v enter j hj
      by_cases same : owner j = m
      · exact far j hj same written near
      · exact apart_bytes apart (i := owner j + 1) (j := m + 1) (Nat.succ_lt_succ ho) (Nat.succ_lt_succ hm)
          (fun e => same (Nat.succ.inj e)) (Or.inl (within.1 written)) (within.2 q near) here

/-- The same for a callee with the certificate `Works`. -/
theorem callBlocks {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool} {kept : Nat}
    {answer : Answer} {results : List RegBits} {allowed : State → Ins blocks → Rows arrays → Prop}
    {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : Works f reaches blocks arrays inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (now : OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V) (apart : ApartAll [] (⟨true, below s N, N⟩ :: rest))
    (room : StackGiven N E s) (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0)
    (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      All (only E (f :: reaches) (Layout.pc base t i + 4#64)) v blocks xs ∧
      Supply (only E (f :: reaches) (Layout.pc base t i + 4#64)) v arrays ys)
    (owner : Nat → Nat)
    (owned : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ∀ j (hj : j < (calleeData blocks arrays v xs ys).length),
        ∃ ho : owner j < rest.length, Within (calleeData blocks arrays v xs ys)[j] rest[owner j])
    (split : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ∀ a b (ha : a < (calleeData blocks arrays v xs ys).length) (hb : b < (calleeData blocks arrays v xs ys).length),
        a < b → owner a = owner b →
        ((calleeData blocks arrays v xs ys)[a].written = false ∧ (calleeData blocks arrays v xs ys)[b].written = false) ∨
        Apart (calleeData blocks arrays v xs ys)[a].start (calleeData blocks arrays v xs ys)[a].size
          (calleeData blocks arrays v xs ys)[b].start (calleeData blocks arrays v xs ys)[b].size) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas (⟨true, below s N, N⟩ :: rest)) n u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ Run E (k + n) s d ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) ∧
      OthersUnchanged s (⟨true, below s N, N⟩ :: rest) w.V ∧
      (∀ (ps : List Part) (y : Contents ps), Inside F ps → BlockHolds s (frame F ps) out.V y → BlockHolds s (frame F ps) w.V y) ∧
      ∀ m (hm : m < rest.length) q, Claim.bytes rest[m].start rest[m].size q →
        (∀ j (hj : j < (calleeData blocks arrays v xs ys).length), owner j = m → (calleeData blocks arrays v xs ys)[j].written = true →
          ¬ Claim.bytes (calleeData blocks arrays v xs ys)[j].start (calleeData blocks arrays v xs ys)[j].size q) →
        w.V q = out.V q :=
  callBlocksAt (more := []) (most := most) caller good det loaded live ok back (fun _ _ => worksAt cert) (fun _ h => nomatch h) saves cursor path snap now apart room
    fit whole lane sp xs ys numbers given owner owned split

/-! ## A struct after the call -/

/-- A field at byte `at'` of a part that starts at byte `off`, and the same field counted from the start of the whole struct. -/
theorem partView {V : Bytes} {p : BitVec 64} {off at' whole m : Nat} {d : BitVec (m * 8)} (sum : whole = off + at') :
    wordView V (p + BitVec.ofNat 64 off + BitVec.ofNat 64 at') m d ↔ wordView V (p + BitVec.ofNat 64 whole) m d := by
  subst sum
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- The new contents `z` of a caller's struct with old contents `x`, of which the bytes `[off, off + size)` were handed on as a
struct with the fields `cs`, which now hold `y`. Each element lies outside that part and is as before, or `y` says what it holds. -/
def Patched (off size : Nat) (cs : List Part) (y : Contents cs) : (ps : List Part) → Contents ps → Contents ps → Prop
  | [], _, _ => True
  | p :: ps, x, z => (∀ i (hi : i < p.count),
      ((p.offset + p.size * i + p.size ≤ off ∨ off + size ≤ p.offset + p.size * i) ∧ z.1[i] = x.1[i]) ∨
      ∀ (V : Bytes) (base : BitVec 64), Claim.Memory.Holds V (base + BitVec.ofNat 64 off) cs y →
        wordView V (base + BitVec.ofNat 64 (p.offset + p.size * i)) p.size z.1[i]) ∧ Patched off size cs y ps x.2 z.2

theorem patched_holds {V U : Bytes} {base : BitVec 64} {off size all : Nat} {cs : List Part} {y : Contents cs}
    (same : ∀ j < all, (j < off ∨ off + size ≤ j) → U (base + BitVec.ofNat 64 j) = V (base + BitVec.ofNat 64 j))
    (new : Claim.Memory.Holds U (base + BitVec.ofNat 64 off) cs y) : (ps : List Part) → (x z : Contents ps) → Inside all ps →
    Claim.Memory.Holds V base ps x → Patched off size cs y ps x z → Claim.Memory.Holds U base ps z
  | [], _, _, _, _, _ => trivial
  | p :: ps, x, z, inside, old, patch => by
    refine ⟨fun i hi => ?_, patched_holds same new ps x.2 z.2 (fun q m => inside q (List.mem_cons_of_mem _ m)) old.2 patch.2⟩
    rcases patch.1 i hi with ⟨far, e⟩ | now
    · rw [e]
      have bound := element_inside (inside p List.mem_cons_self) hi
      refine Versions.wordView.carry (old.1 i hi) fun j hj => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact same _ (by omega) (by omega)
    · exact now U base new

/-- A caller's struct `b` after a call that got its bytes `[off, off + c.size)` as a struct `c` to update. `away` comes from the last
part of `callBlocks`; it also covers the case that the callee got a second part of `b` that it only read. `covered`: a field of
the callee is no padding of the caller. -/
theorem updatedPart {b c : Block} {V : Bytes} {off : Nat} {y : Contents c.parts} {x z : Contents b.parts}
    (enter : Entry E target pc s out v) (now : BlockHolds s b out.V x) (after : WrittenBlock v c V y)
    (eq : ∀ q, Untagged q → w.V q = V q) (at' : c.base v = b.base s + BitVec.ofNat 64 off) (low : (b.base s).toNat + b.size ≤ 2^55)
    (fit : off + c.size ≤ b.size) (inside : Inside b.size b.parts) (inside' : Inside c.size c.parts) (tight : c.loose = false)
    (covered : b.loose = false → ∀ j < c.size, inPart c.parts j → inPart b.parts (off + j))
    (away : ∀ j < b.size, (j < off ∨ off + c.size ≤ j) → w.V (b.base s + BitVec.ofNat 64 j) = out.V (b.base s + BitVec.ofNat 64 j))
    (patch : Patched off c.size c.parts y b.parts x z) : BlockHolds s b w.V z := by
  classical
  have start : (b.base s + BitVec.ofNat 64 off).toNat = (b.base s).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨fields, padding⟩ := wrote enter after eq at' (by rw [start]; omega) inside' tight
  refine ⟨patched_holds away fields b.parts x z inside now.parts patch, fun whole j hj pad => ?_⟩
  refine Eq.trans ?_ (now.padding whole j hj pad)
  by_cases far : j < off ∨ off + c.size ≤ j
  · exact away j hj far
  · have e := padding (j - off) (by omega) fun field => pad (by
      have h := covered whole (j - off) (by omega) field
      rwa [(by omega : off + (j - off) = j)] at h)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, (by omega : off + (j - off) = j)] at e
    exact e

end CertiFFI.Card.Entry.CallSafety.PathCall
end
