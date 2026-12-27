/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointCallBlocks
public import CertiFFI.Card.Entry.CallSafety.JointSecond

/-! arrays in the caller's own stack frame, passed to a callee that is known by its certificate only.
The frame is the `F` bytes directly below the stack pointer at the entry, from SP - F to SP; bytes below SP - F are lent to the callee. An array of the frame is an
ordinary array of the claim's kind with the place `.belowSP m`. What it holds is known from the first store on, or from the certificate of a callee
that fills it; nothing is promised before. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Versions (Apart SameOn Effect wordView)
open IsaWitness.Release.Export.KitMem (Untagged)
open Claim (Code Loaded only)
open Claim.Memory PathCall
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {base target pc : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i k F N most kept : Nat}
  {f : Code} {reaches : List Code} {s u v d : State} {out w : StateSnap} {rest : List Area}

/-! ## The own stack in two parts: what is lent below, and the frame -/

abbrev lentArea (s : State) (N F : Nat) : Area := ⟨true, below s N, N - F⟩
abbrev frameArea (s : State) (F : Nat) : Area := ⟨true, below s F, F⟩

theorem below_nat (room : StackGiven N E s) {m : Nat} (le : m ≤ N) : (below s m).toNat = s.regs.SP_EL0.toNat - m := by
  have a := room.room
  have b := room.low
  unfold below
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem below_up (room : StackGiven N E s) {m : Nat} (le : m ≤ N) : below s m = below s N + BitVec.ofNat 64 (N - m) := by
  have a := room.room
  have b := room.low
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, below_nat room le, below_nat room (Nat.le_refl N), BitVec.toNat_ofNat]
  omega

theorem lent_own (q : BitVec 64) (h : Claim.bytes (below s N) (N - F) q) : Claim.bytes (below s N) N q := by
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨j, by omega, rfl⟩

/-- Bytes counted from `below s m` are bytes of the own stack. -/
theorem local_own (room : StackGiven N E s) {m n : Nat} (le : m ≤ N) (fit : n ≤ m) (q : BitVec 64) (h : Claim.bytes (below s m) n q) :
    Claim.bytes (below s N) N q := by
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨N - m + j, by omega, ?_⟩
  rw [below_up room le, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem lent_frame_apart (room : StackGiven N E s) (fit : F ≤ N) : Apart (below s N) (N - F) (below s F) F := by
  intro j hj
  have a := room.room
  have b := room.low
  rw [below_up room fit, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- The caller's areas with its own stack in two parts lie apart, too. -/
theorem split_apart (room : StackGiven N E s) (fit : F ≤ N) (h : ApartAll [] ((⟨true, below s N, N⟩ : Area) :: rest)) :
    ApartAll [] (lentArea s N F :: frameArea s F :: rest) := by
  refine calleeApart (fun j => j - 1) h ?_ ?_
  · intro j hj
    match j, hj with
    | 0, _ => exact ⟨Nat.succ_pos _, fun _ => rfl, lent_own⟩
    | 1, _ => exact ⟨Nat.succ_pos _, fun _ => rfl, local_own room fit (Nat.le_refl F)⟩
    | j + 2, hj => exact ⟨Nat.lt_of_succ_lt_succ hj, id, fun _ => id⟩
  · intro a b ha hb lt same
    have a0 : a = 0 := by omega
    have b1 : b = 1 := by omega
    subst a0 b1
    exact Or.inr (lent_frame_apart room fit)

/-- What the callee may write below the frame is in the lent part. -/
theorem lent_low {q : BitVec 64} {m : Nat} (room : StackGiven N E s) (fit : F + m ≤ N) (sp : v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (h : Claim.bytes (below v m) m q) : Claim.bytes (below s N) (N - F) q := by
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨N - F - m + j, by omega, ?_⟩
  have a := room.room
  have b := room.low
  rw [below, below, sp]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## The call -/

/-- BL, callee, RET, as `callBlocksAt`, but the callee's structs and arrays may also lie in the caller's own frame. `owner j = 0`: data area `j` of the
callee lies in the frame; `owner j = m + 1`: in area `m` of `rest`. Afterwards each byte of the frame and of `rest` that lies in no WRITTEN area of the
callee is as before. -/
theorem callFrameAt {more : List Area} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool}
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
        ∃ ho : owner j < (frameArea s F :: rest).length, Within (calleeData blocks arrays v xs ys)[j] (frameArea s F :: rest)[owner j])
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
      ∀ m (hm : m < (frameArea s F :: rest).length) q, Claim.bytes (frameArea s F :: rest)[m].start (frameArea s F :: rest)[m].size q →
        (∀ j (hj : j < (calleeData blocks arrays v xs ys).length), owner j = m → (calleeData blocks arrays v xs ys)[j].written = true →
          ¬ Claim.bytes (calleeData blocks arrays v xs ys)[j].start (calleeData blocks arrays v xs ys)[j].size q) →
        w.V q = out.V q := by
  have small : F ≤ N := by omega
  have parts := split_apart room small apart
  have spv (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 F := enter.regs.sp.trans sp
  have all (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      ∀ j (hj : j < (calleeAreas blocks arrays (stack v xs ys) v xs ys).length),
        ∃ ho : ownerAll owner j < (lentArea s N F :: frameArea s F :: rest).length,
          Within (calleeAreas blocks arrays (stack v xs ys) v xs ys)[j] (lentArea s N F :: frameArea s F :: rest)[ownerAll owner j] := by
    intro j hj
    obtain ⟨_, _, le, _⟩ := numbers v enter
    cases j with
    | zero => exact ⟨Nat.succ_pos _, fun _ => rfl, fun q h => lent_low room (by omega) (spv v enter) h⟩
    | succ j =>
      obtain ⟨ho, within⟩ := owned v enter j (Nat.lt_of_succ_lt_succ hj)
      exact ⟨Nat.succ_lt_succ ho, within⟩
  -- Each of the parts lies in an area of the claim.
  have back' : ∀ c ∈ lentArea s N F :: frameArea s F :: rest, ∃ e ∈ (⟨true, below s N, N⟩ : Area) :: rest, Within c e := by
    intro c mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, List.mem_cons_self, fun _ => rfl, lent_own⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, List.mem_cons_self, fun _ => rfl, local_own room small (Nat.le_refl F)⟩
    · exact ⟨c, List.mem_cons_of_mem _ mem, id, fun _ => id⟩
  have covers (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) (a : Area)
      (mem : a ∈ calleeAreas blocks arrays (stack v xs ys) v xs ys) :
      ∃ c ∈ lentArea s N F :: frameArea s F :: rest, Within a c := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨ho, within⟩ := all v enter j hj
    exact ⟨_, List.getElem_mem ho, within⟩
  have claimed (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) (a : Area)
      (mem : a ∈ calleeAreas blocks arrays (stack v xs ys) v xs ys) : ∃ c ∈ (⟨true, below s N, N⟩ : Area) :: rest, Within a c := by
    obtain ⟨c, hc, w1, b1⟩ := covers v enter a mem
    obtain ⟨e, he, w2, b2⟩ := back' c hc
    exact ⟨e, he, fun h => w2 (w1 h), fun q h => b2 q (b1 q h)⟩
  have supplied (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      Supplied blocks arrays inputs [] allowed stack (only E (f :: reaches) (Layout.pc base t i + 4#64)) v xs ys := by
    obtain ⟨regs, may, le, part⟩ := numbers v enter
    obtain ⟨structs, rows⟩ := given v enter
    refine ⟨regs, structs, rows, may, fun _ => lend enter room (by omega) whole part lane sp, ?_⟩
    refine calleeApart (ownerAll owner) parts (all v enter) fun a b ha hb lt same => ?_
    cases b with
    | zero => exact absurd lt (Nat.not_lt_zero _)
    | succ b =>
      cases a with
      | zero => exact absurd same (Nat.succ_ne_zero _).symm
      | succ a =>
        exact split v enter a b (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) (Nat.lt_of_succ_lt_succ lt) (Nat.succ.inj same)
  obtain ⟨v, d, w, n, enter, run, log, next, seen, left⟩ :=
    callWorksAt (scope := InAreas (⟨true, below s N, N⟩ :: rest)) caller good det loaded live ok back cursor path snap cert saves
      (fun c mem => (still c mem).1) xs ys (fun v enter => ⟨supplied v enter, apartMore apart (supplied v enter).apart (claimed v enter)
        fun c mem => ⟨(still c mem).1, List.mem_cons_of_mem _ (still c mem).2⟩⟩) (fun v enter q ⟨a, mem, h⟩ => by
        rcases List.mem_append.mp mem with mem | mem
        case inr => exact ⟨a, List.mem_cons_of_mem _ (still a mem).2, h⟩
        obtain ⟨c, hc, within⟩ := claimed v enter a mem
        exact ⟨c, hc, within.2 q h⟩)
  have le := (numbers v enter).2.2.1
  refine ⟨v, d, w, _, enter, run, log, next, path.append run, seen, left, ?_, ?_⟩
  · refine outside now left.others fun a mem written q h => ?_
    obtain ⟨c, hc, within⟩ := claimed v enter a mem
    exact ⟨c, hc, within.1 written, within.2 q h⟩
  · intro m hm q here far
    refine left.others q fun a mem written near => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact apart_bytes parts (i := 0) (j := m + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hm) (Nat.succ_ne_zero _).symm (Or.inl rfl)
        (lent_low room (by omega) (spv v enter) near) here
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨ho, within⟩ := owned v enter j hj
      by_cases same : owner j = m
      · exact far j hj same written near
      · exact apart_bytes parts (i := owner j + 1) (j := m + 1) (Nat.succ_lt_succ ho) (Nat.succ_lt_succ hm)
          (fun e => same (Nat.succ.inj e)) (Or.inl (within.1 written)) (within.2 q near) here

/-! ## An array of the frame, before and after the call -/

/-- `n` elements of `size` bytes, the first one `m` bytes below the stack pointer at the entry. -/
abbrev localArray (m size n : Nat) : ArrayArg := ⟨size, .belowSP m, .fixed n, .update⟩

/-- The number of elements, as `ArrayGiven` asks for it. -/
def Counted (a : ArrayArg) (s : State) (xs : List (BitVec (a.size * 8))) : Prop := match a.length with
  | .fixed n => xs.length = n
  | .reg r => (Claim.arg 64 s r).toNat = xs.length
  | .endAt r => Claim.arg 64 s r = a.place.address s + BitVec.ofNat 64 (a.size * xs.length)
  | .sum k ts => ts.foldl (fun n t => n + t.1 * (Claim.arg 64 s t.2).toNat) k = xs.length
  | .stored p o z => (if p.address s = 0 then 0 else (number (Claim.memory s) (p.address s + BitVec.ofNat 64 o) z).toNat) = xs.length
  | .computed n p o t => n.length s p o t = xs.length
  | .upTo stop limit => ∃ before last, xs = before ++ last.toList ∧ EndsAt stop (limit.map (·.of s)) before last
  | .given => True
  | .asMany p r z => ((Claim.arg 64 s r).toNat - (Claim.arg 64 s p).toNat) / z = xs.length
  | .anywhere n => xs.length = 8 * n

theorem local_write (room : StackGiven N E s) {m n : Nat} (le : m ≤ N) (fit : n ≤ m) : Access.WriteGrant E s (below s m) n := by
  rw [below_up room le]
  have g := room.bytes.write (N - m) n (by omega)
  refine ⟨⟨g.access.low, g.normal⟩, fun j hj => ?_, g.inW⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact room.bytes.byte _ (by omega)

/-- Every byte of a known array is there. -/
theorem words_present {V : Bytes} {p : BitVec 64} {size : Nat} {xs : List (BitVec (size * 8))} (h : StoreLoop.Words V p size xs) :
    ∀ j < size * xs.length, (V (p + BitVec.ofNat 64 j)).isSome := by
  intro j hj
  have pos : 0 < size := by
    rcases Nat.eq_zero_or_pos size with zero | pos
    · have none : size * xs.length = 0 := by simp only [zero, Nat.zero_mul]
      omega
    · exact pos
  have byte := h (j / size) (Nat.div_lt_of_lt_mul hj) (j % size) (Nat.mod_lt _ pos)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at byte
  rw [byte]
  rfl

theorem words_same {V U : Bytes} {p : BitVec 64} {size : Nat} {xs : List (BitVec (size * 8))} (h : StoreLoop.Words V p size xs)
    (same : SameOn V U p (size * xs.length)) : StoreLoop.Words U p size xs := by
  intro j hj
  refine Versions.View.carry (h j hj) (same.slice _ _ ?_)
  have := Nat.mul_le_mul_left size (show j + 1 ≤ xs.length from hj)
  rwa [Nat.mul_succ] at this

/-- An array of the frame, or its front part, for a callee with the certificate `Works`. A callee that FILLS it needs nothing about what it holds;
one that reads or updates it needs `reads`: every element was stored before. -/
theorem localGiven {c : ArrayArg} {r m : Nat} {xs : List (BitVec (c.size * 8))} {fs : List Code} {next : BitVec 64}
    (enter : Entry E target pc s out v) (room : StackGiven N E s) (le : m ≤ N) (fit : c.size * xs.length ≤ m)
    (unit : 16 % c.size = 0) (lane : m % c.size = 0) (place : c.place = .reg r) (ne : r ≠ 30)
    (pointer : Claim.reg 64 out.g r = below s m) (count : Counted c v xs)
    (reads : c.use = .read ∨ c.use = .update → StoreLoop.Words out.V (below s m) c.size xs) : ArrayGiven c (only E fs next) v xs := by
  have a := room.room
  have b := room.low
  have start : c.place.address v = below s m := by
    rw [place]
    exact (enter.argAt ne 64).trans pointer
  have low : (below s m).toNat + c.size * xs.length ≤ 2^55 := by
    rw [below_nat room le]
    omega
  have grant := local_write room le fit
  refine ⟨count, ?_, ?_, fun use => ⟨?_, ?_⟩, fun _ => ?_⟩
  · rw [start]; exact low
  · rw [start, below_nat room le]
    have sixteen := Nat.dvd_of_mod_eq_zero unit
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_trans sixteen (Nat.dvd_of_mod_eq_zero room.aligned)) (Nat.dvd_of_mod_eq_zero lane))
  · rw [start]; exact grantAt enter grant.toNormal (words_present (reads use))
  · rw [start]
    refine words_same (reads use) fun j hj => enter.memoryAt (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [start]; exact writeGrantAt enter grant

/-- What an array of the frame holds after a callee has written it: what the model gives. `V` and `eq` come from `Left.written`. -/
theorem localAfter {size m r n : Nat} {V : Bytes} {ys : List (BitVec (size * 8))} (enter : Entry E target pc s out v) (room : StackGiven N E s)
    (le : m ≤ N) (fit : size * n ≤ m) (ne : r ≠ 30) (pointer : Claim.reg 64 out.g r = below s m) (eq : ∀ q, Untagged q → w.V q = V q)
    (len : ys.length = n) (after : StoreLoop.Words V ((Place.reg r).address v) size ys) : ArrayHolds s (localArray m size n) w.V n ys := by
  subst len
  have start : (Place.reg r).address v = below s m := (enter.argAt ne 64).trans pointer
  rw [start] at after
  have a := room.room
  have b := room.low
  refine ⟨rfl, words_same after fun j hj => eq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)⟩
  have hj : j < size * ys.length := hj
  show (below s m + BitVec.ofNat 64 j).toNat < 2 ^ 55
  rw [BitVec.toNat_add, below_nat room le, BitVec.toNat_ofNat]
  omega

/-- Two parts of the frame, counted from the top. -/
theorem local_apart (room : StackGiven N E s) {a b n m : Nat} (la : a ≤ N) (lb : b ≤ N) (fa : n ≤ a) (fb : m ≤ b)
    (away : b ≤ a - n ∨ a ≤ b - m) : Apart (below s a) n (below s b) m := by
  have x := room.room
  have y := room.low
  intro j hj
  rw [BitVec.toNat_sub, BitVec.toNat_add, below_nat room la, below_nat room lb, BitVec.toNat_ofNat]
  omega

/-- A part of the frame that no written area of the callee covers keeps its bytes. `same` is the last part of `callFrameAt` for `m = 0`. -/
theorem local_keeps {V U : Bytes} (room : StackGiven N E s) {a n : Nat} (small : F ≤ N) (la : a ≤ F) (fa : n ≤ a) {data : List Area}
    (same : ∀ q, Claim.bytes (below s F) F q → (∀ c ∈ data, c.written = true → ¬ Claim.bytes c.start c.size q) → U q = V q)
    (away : ∀ c ∈ data, c.written = true → Apart c.start c.size (below s a) n) : SameOn V U (below s a) n := by
  intro j hj
  refine same _ ?_ fun c mem written => apart_iff.mp (away c mem written) j hj
  refine ⟨F - a + j, by omega, ?_⟩
  rw [below_up room (Nat.le_trans la small), below_up room small, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  omega

/-! ## The same for a callee that declares the buffer as a struct, for example with one field `w : U32[4]` -/

/-- Every byte of `size` is there, if the parts leave no gap. -/
theorem local_full {V : Bytes} {p : BitVec 64} {ps : List Part} {x : Contents ps} {size : Nat} (h : Claim.Memory.Holds V p ps x)
    (all : coveredBy ps 0 size = true) : ∀ j < size, (V (p + BitVec.ofNat 64 j)).isSome :=
  fun j hj => holdsPresent ps x h j (coveredBy_at all (Nat.zero_le _) (by omega))

/-- A struct in the frame for a callee with the certificate `Works`. `le` is strict: with `m = N` the struct could start at address 0, which a
callee's struct never does. A frame that saves x30 below the buffer has it. `reads` is asked only if the callee reads the old contents. -/
theorem localStruct {c : Block} {r m : Nat} {y : Contents c.parts} {fs : List Code} {next : BitVec 64}
    (enter : Entry E target pc s out v) (room : StackGiven N E s) (le : m < N) (fit : c.size ≤ m)
    (unit : 16 % c.align = 0) (lane : m % c.align = 0) (place : c.place = .reg r) (ne : r ≠ 30)
    (pointer : Claim.reg 64 out.g r = below s m) (inside : ∀ q ∈ c.parts, q.offset + q.size * q.count ≤ c.size)
    (reads : c.use = .read ∨ c.use = .update →
      Claim.Memory.Holds out.V (below s m) c.parts y ∧ Valid c.parts y ∧ ∀ j < c.size, (out.V (below s m + BitVec.ofNat 64 j)).isSome) :
    BlockGiven c (only E fs next) v y := by
  have a := room.room
  have b := room.low
  have start : c.base v = below s m := by
    rw [Block.base, place]
    exact (enter.argAt ne 64).trans pointer
  have low : (below s m).toNat + c.size ≤ 2^55 := by
    rw [below_nat room (Nat.le_of_lt le)]
    omega
  have grant := local_write room (Nat.le_of_lt le) fit
  refine ⟨?_, ?_, ?_, fun use => ⟨?_, ?_, (reads use).2.1⟩, fun _ => ?_⟩
  · rw [start]
    intro zero
    have e := congrArg BitVec.toNat zero
    rw [below_nat room (Nat.le_of_lt le)] at e
    have z : (0 : BitVec 64).toNat = 0 := rfl
    omega
  · rw [start]; exact low
  · rw [start, below_nat room (Nat.le_of_lt le)]
    have sixteen := Nat.dvd_of_mod_eq_zero unit
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_trans sixteen (Nat.dvd_of_mod_eq_zero room.aligned)) (Nat.dvd_of_mod_eq_zero lane))
  · rw [start]; exact grantAt enter grant.toNormal (reads use).2.2
  · rw [start]; exact holdsAt enter low c.parts y inside (reads use).1
  · rw [start]; exact writeGrantAt enter grant

/-- What the struct in the frame holds after the call. `V`, `eq` and `after` come from `Left.written`. -/
theorem localWrote {c : Block} {r m : Nat} {V : Bytes} {y : Contents c.parts} (enter : Entry E target pc s out v) (room : StackGiven N E s)
    (le : m ≤ N) (fit : c.size ≤ m) (place : c.place = .reg r) (ne : r ≠ 30) (pointer : Claim.reg 64 out.g r = below s m)
    (inside : Inside c.size c.parts) (eq : ∀ q, Untagged q → w.V q = V q) (after : WrittenBlock v c V y) :
    Claim.Memory.Holds w.V (below s m) c.parts y := by
  have start : c.base v = below s m := by
    rw [Block.base, place]
    exact (enter.argAt ne 64).trans pointer
  have b := room.low
  have after := after.1
  rw [start] at after
  refine Holds.carry (size := c.size) (fun j hj => eq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)) c.parts y inside after
  have a := room.room
  rw [BitVec.toNat_add, below_nat room le, BitVec.toNat_ofNat]
  omega

/-! ## Wide stores and loads on an array of bytes: gcc writes and reads local byte arrays 2, 4 or 8 bytes at a time -/

/-- The bytes of a number, lowest first. -/
def bytesOf (k : Nat) (d : BitVec (k * 8)) : List (BitVec (1 * 8)) := (List.range k).map fun j => d.extractLsb' (8 * j) 8

theorem bytesOf_length (k : Nat) (d : BitVec (k * 8)) : (bytesOf k d).length = k := by simp [bytesOf]
theorem bytesOf_get {k j : Nat} (d : BitVec (k * 8)) (hj : j < k) : (bytesOf k d)[j]?.getD 0 = d.extractLsb' (8 * j) 8 := by
  simp [bytesOf, hj]

/-- One stored number is an array of its bytes: what a callee that reads bytes asks for after `str w0, [sp, 12]`. -/
theorem words_of_store {V : Bytes} {p : BitVec 64} {k : Nat} {d : BitVec (k * 8)} (h : wordView V p k d) : StoreLoop.Words V p 1 (bytesOf k d) := by
  intro j hj j0 h0
  obtain rfl : j0 = 0 := by omega
  rw [bytesOf_length] at hj
  rw [bytesOf_get d hj, Nat.one_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine (h j hj).trans (congrArg some ?_)
  exact (extract_all (w := 8) _).symm

/-- `k` bytes of an array of bytes from byte `j` on, read as one number. -/
theorem load_of_words {V : Bytes} {p : BitVec 64} {xs : List (BitVec (1 * 8))} (h : StoreLoop.Words V p 1 xs) {j k : Nat} (fit : j + k ≤ xs.length) :
    wordView V (p + BitVec.ofNat 64 j) k (Versions.pack (fun a => xs[j + a]?.getD 0) k) := by
  intro a ha
  have byte := h (j + a) (by omega) 0 Nat.one_pos
  rw [Nat.one_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.ofNat_add, ← BitVec.add_assoc] at byte
  refine byte.trans (congrArg some ?_)
  refine Eq.trans ?_ (Versions.pack_byte (fun a => xs[j + a]?.getD 0) ha).symm
  exact extract_all (w := 8) _

/-- Two arrays that touch are one array: a buffer that is written in several stores. -/
theorem words_append {V : Bytes} {p : BitVec 64} {size : Nat} {xs ys : List (BitVec (size * 8))} (h : StoreLoop.Words V p size xs)
    (h' : StoreLoop.Words V (p + BitVec.ofNat 64 (size * xs.length)) size ys) : StoreLoop.Words V p size (xs ++ ys) := by
  intro j hj
  by_cases lt : j < xs.length
  · rw [List.getElem?_append_left lt]
    exact h j lt
  · have ge : xs.length ≤ j := Nat.le_of_not_lt lt
    rw [List.length_append] at hj
    have h := h' (j - xs.length) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_sub_cancel' ge] at h
    rw [List.getElem?_append_right ge]
    exact h
end CertiFFI.Card.Entry.CallSafety.Joint
end
