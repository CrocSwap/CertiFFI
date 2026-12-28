/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointLocal
public import CertiFFI.Card.Entry.CallSafety.FrameSlots
public import CertiFFI.Card.Entry.CallSafety.WorksWrite

/-! one theorem for each kind of step that joint_local.py writes: a store into the own frame, forgetting old
slots, a load, and a call whose struct or array is a buffer of the own frame. The frame is `frame N ps`: `ps` lists the known slots, of any width. -/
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

variable {plan : AccessPlan} {E : Env} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i k N most kept : Nat}
  {f : Code} {reaches : List Code} {s u : State} {out : StateSnap} {rest : List Area} {ps : List Part} {y : Contents ps} {V U : Bytes}

instance (off n : Nat) (ps : List Part) : Decidable (Free off n ps) :=
  inferInstanceAs (Decidable (∀ p ∈ ps, p.offset + p.size * p.count ≤ off ∨ off + n ≤ p.offset))

abbrev ownAll (s : State) (N : Nat) (rest : List Area) : List Area := (⟨true, below s N, N⟩ : Area) :: rest
/-- What a cut says about the memory: the slots of the frame, the caller's other areas as at the entry or as last written, and everything else. -/
def Kept (V U : Bytes) (rest : List Area) : Prop := ∀ a ∈ rest, SameOn V U a.start a.size
theorem Kept.trans {W : Bytes} (h : Kept V U rest) (h' : Kept U W rest) : Kept V W rest := fun a m j hj => (h' a m j hj).trans (h a m j hj)

/-- A store of any width into the own frame. -/
theorem localStore {p : BitVec 64} {off n : Nat} {d v : BitVec (n * 8)} (room : StackGiven N E s) (sep : ApartAll [] (ownAll s N rest))
    (low : ∀ a ∈ rest, a.start.toNat + a.size ≤ 2^55) (old : BlockHolds s (frame N ps) V y) (others : OthersUnchanged s (ownAll s N rest) V)
    (addr : p = below s N + BitVec.ofNat 64 off) (data : d = v) (eq : U = patch V p n fun j => d.extractLsb' (8 * j) 8)
    (fit : off + n ≤ N) (small : N ≤ 2^55) (inside : Inside N ps) (free : Free off n ps) :
    BlockHolds s (frame N (⟨off, n, 1, []⟩ :: ps)) U ((#v[v], y) : Contents (⟨off, n, 1, []⟩ :: ps)) ∧ OthersUnchanged s (ownAll s N rest) U ∧ Kept V U rest := by
  subst addr eq
  have eff := Versions.Effect.ofWord V (below s N + BitVec.ofNat 64 off) n d
  refine ⟨frame_new old eff (stored_view V _ n data (by omega)) fit small inside free,
    others.store (a := ⟨true, below s N, N⟩) List.mem_cons_self rfl fit eff, fun a mem => eff.keep ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  exact sep.store (i := 0) (j := j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (Nat.succ_ne_zero j).symm rfl (fun _ => ⟨List.not_mem_nil, List.not_mem_nil⟩)
    room.bytes.low (low _ mem) fit

/-- A load of any width from a known slot. -/
theorem localLoad {p : BitVec 64} {off n : Nat} {v : BitVec (n * 8)} (room : StackGiven N E s) (addr : p = below s N + BitVec.ofNat 64 off)
    (fit : off + n ≤ N) (view : wordView V (below s N + BitVec.ofNat 64 off) n v) : ReadOK s V p n v := by
  subst addr
  have g := room.bytes.write off n fit
  exact ⟨view, g.normal, g.access.low⟩

/-- A slot, counted from the start of the buffer that lies `m` bytes below the top. -/
theorem slotIn {m off k n : Nat} {v : BitVec (n * 8)} (room : StackGiven N E s) (le : m ≤ N) (at_ : k = N - m + off)
    (view : wordView V (below s N + BitVec.ofNat 64 k) n v) : wordView V (below s m + BitVec.ofNat 64 off) n v := by
  subst at_
  rwa [below_up room le, BitVec.add_assoc, ← BitVec.ofNat_add]
theorem slotOut {m off k n : Nat} {v : BitVec (n * 8)} (room : StackGiven N E s) (le : m ≤ N) (at_ : k = N - m + off)
    (view : wordView V (below s m + BitVec.ofNat 64 off) n v) : wordView V (below s N + BitVec.ofNat 64 k) n v := by
  subst at_
  rwa [below_up room le, BitVec.add_assoc, ← BitVec.ofNat_add] at view

/-- What the caller knows behind a call that had a buffer of the own frame: `size` bytes, the first one `m` below the top. A slot that lies beside
the buffer keeps its value (`beside`), and so do the caller's other areas (`areas`). -/
structure LocalAfter (s : State) (N F m size : Nat) (written : Bool) (rest : List Area) (out w : StateSnap) : Prop where
  others : OthersUnchanged s (ownAll s N rest) w.V
  areas : Kept out.V w.V rest
  beside : ∀ {off n : Nat} {v : BitVec (n * 8)}, N - F ≤ off → off + n ≤ N → (written = false ∨ off + n ≤ N - m ∨ N - m + size ≤ off) →
    wordView out.V (below s N + BitVec.ofNat 64 off) n v → wordView w.V (below s N + BitVec.ofNat 64 off) n v

theorem LocalAfter.slots {F m size : Nat} {written : Bool} {out w : StateSnap} (room : StackGiven N E s) (fit : F ≤ N) (le : m ≤ N) (sz : size ≤ m)
    (others : OthersUnchanged s (ownAll s N rest) w.V)
    (keeps : ∀ j (hj : j < (frameArea s F :: rest).length) q, Claim.bytes (frameArea s F :: rest)[j].start (frameArea s F :: rest)[j].size q →
      (j = 0 → written = true → ¬ Claim.bytes (below s m) size q) → w.V q = out.V q) : LocalAfter s N F m size written rest out w := by
  refine ⟨others, fun a mem i hi => ?_, fun {off n v} lo hi away view => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact keeps (j + 1) (Nat.succ_lt_succ hj) _ ⟨i, hi, rfl⟩ fun e => absurd e (Nat.succ_ne_zero j)
  · have up := below_up room (m := N - off) (Nat.sub_le _ _)
    rw [show N - (N - off) = off by omega] at up
    rw [← up] at view ⊢
    refine Versions.wordView.carry view (local_keeps (F := F) (a := N - off) (n := n) (data := [⟨written, below s m, size⟩]) room fit (by omega) (by omega)
      (fun q h far => keeps 0 (Nat.succ_pos _) q h fun _ wr => far _ List.mem_cons_self wr) fun c mem wr => ?_)
    obtain rfl := List.mem_singleton.mp mem
    show Apart (below s m) size (below s (N - off)) n
    refine local_apart room le (Nat.sub_le _ _) sz (by omega) ?_
    rcases away with no | up | down
    · exact absurd (no.symm.trans wr) (by decide)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

section Call
variable {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits} {r F m : Nat} {use : Use}

/-- A call that hands on ONE struct, which is a buffer of the own frame. -/
theorem callLocalStruct {size align : Nat} {parts : List Part} {loose : Bool}
    {allowed : State → Ins [⟨.reg r, size, align, parts, use, false, loose⟩] → Rows [] → Prop}
    {stack : State → Ins [⟨.reg r, size, align, parts, use, false, loose⟩] → Rows [] → Nat}
    {value : State → Ins [⟨.reg r, size, align, parts, use, false, loose⟩] → Rows [] →
      answer.Value × Outs [⟨.reg r, size, align, parts, use, false, loose⟩] × Results []}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true) (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : Works f reaches [⟨.reg r, size, align, parts, use, false, loose⟩] [] inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (now : OthersUnchanged s (ownAll s N rest) out.V) (sep : ApartAll [] (ownAll s N rest)) (room : StackGiven N E s)
    (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (inFrame : m ≤ F) (le : m < N) (sz : size ≤ m) (unit : 16 % align = 0) (even : m % align = 0) (ne : r ≠ 30) (inside : Inside size parts)
    (pointer : Claim.reg 64 out.g r = below s m) (x : Contents parts)
    (reads : use = .read ∨ use = .update → Claim.Memory.Holds out.V (below s m) parts x ∧ Valid parts x ∧ ∀ j < size, (out.V (below s m + BitVec.ofNat 64 j)).isSome)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v (x, ()) () ∧ stack v (x, ()) () ≤ most ∧ stack v (x, ()) () % 16 = 0) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧ Recorded plan E (InAreas (ownAll s N rest)) n u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ Run E (k + n) s d ∧ atSnap s w d ∧
      Left [⟨.reg r, size, align, parts, use, false, loose⟩] [] answer results free18 kept (stack v (x, ()) ()) (Layout.pc base t i + 4#64) v out w (x, ()) ()
        (value v (x, ()) ()) ∧ LocalAfter s N F m size use.writes rest out w := by
  have start (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      (Block.base ⟨.reg r, size, align, parts, use, false, loose⟩ v) = below s m := (enter.argAt ne 64).trans pointer
  obtain ⟨v, d, w, n, enter, go, log, next, path', snap', left, others, keeps⟩ :=
    callFrameAt (more := []) (blocks := [⟨.reg r, size, align, parts, use, false, loose⟩]) (arrays := []) (F := F) (most := most) caller good det loaded live ok back
      (fun _ _ => worksAt cert) (fun _ h => nomatch h) saves cursor path snap now sep room fit whole lane sp (x, ()) () numbers
      (fun v enter => ⟨⟨localStruct enter room le sz unit even rfl ne pointer inside reads, trivial⟩, trivial⟩) (fun _ => 0)
      (fun v enter j hj => by
        have hj : j < 1 := hj
        obtain rfl : j = 0 := by omega
        refine ⟨Nat.succ_pos _, fun _ => rfl, fun q h => ?_⟩
        have h : Claim.bytes (Block.base ⟨.reg r, size, align, parts, use, false, loose⟩ v) size q := h
        rw [start v enter] at h
        obtain ⟨j, hj, rfl⟩ := h
        refine ⟨F - m + j, by show F - m + j < F; omega, ?_⟩
        show below s m + _ = below s F + _
        rw [below_up room (Nat.le_of_lt le), below_up room (m := F) (by omega), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 2
        omega)
      (fun v enter a b ha hb lt _ => by
        have hb : b < 1 := hb
        omega)
  refine ⟨v, d, w, n, enter, go, log, next, path', snap', left, LocalAfter.slots room (by omega) (Nat.le_of_lt le) sz others fun j hj q h far => ?_⟩
  refine keeps j hj q h fun a ha same wr => ?_
  have ha : a < 1 := ha
  obtain rfl : a = 0 := by omega
  show ¬ Claim.bytes (Block.base ⟨.reg r, size, align, parts, use, false, loose⟩ v) size q
  rw [start v enter]
  exact far same.symm wr

/-- What the buffer holds after the callee has updated it. -/
theorem localNew {size align n : Nat} {parts : List Part} {loose : Bool} {target pc next : BitVec 64} {v : State} {w : StateSnap} {x : Contents parts}
    {value : answer.Value × Outs [⟨.reg r, size, align, parts, .update, false, loose⟩] × Results []} (enter : Entry E target pc s out v)
    (room : StackGiven N E s) (le : m ≤ N) (sz : size ≤ m) (ne : r ≠ 30) (pointer : Claim.reg 64 out.g r = below s m) (inside : Inside size parts)
    (left : Left [⟨.reg r, size, align, parts, .update, false, loose⟩] [] answer results free18 kept n next v out w (x, ()) () value) :
    Claim.Memory.Holds w.V (below s m) parts value.2.1.1 := by
  obtain ⟨V, eq, blocks, _⟩ := left.written
  exact localWrote (c := ⟨.reg r, size, align, parts, .update, false, loose⟩) enter room le sz rfl ne pointer inside eq blocks.1

/-- A call that hands on ONE array of a fixed length, which is a buffer of the own frame. -/
theorem callLocalArray {size count : Nat}
    {allowed : State → Ins [] → Rows [⟨size, .reg r, .fixed count, use⟩] → Prop} {stack : State → Ins [] → Rows [⟨size, .reg r, .fixed count, use⟩] → Nat}
    {value : State → Ins [] → Rows [⟨size, .reg r, .fixed count, use⟩] → answer.Value × Outs [] × Results [⟨size, .reg r, .fixed count, use⟩]}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true) (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : Works f reaches [] [⟨size, .reg r, .fixed count, use⟩] inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (now : OthersUnchanged s (ownAll s N rest) out.V) (sep : ApartAll [] (ownAll s N rest)) (room : StackGiven N E s)
    (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (inFrame : m ≤ F) (sz : size * count ≤ m) (unit : 16 % size = 0) (even : m % size = 0) (ne : r ≠ 30)
    (pointer : Claim.reg 64 out.g r = below s m) (xs : List (BitVec (size * 8))) (len : xs.length = count)
    (reads : use = .read ∨ use = .update → StoreLoop.Words out.V (below s m) size xs)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v () (xs, ()) ∧ stack v () (xs, ()) ≤ most ∧ stack v () (xs, ()) % 16 = 0) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧ Recorded plan E (InAreas (ownAll s N rest)) n u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ Run E (k + n) s d ∧ atSnap s w d ∧
      Left [] [⟨size, .reg r, .fixed count, use⟩] answer results free18 kept (stack v () (xs, ())) (Layout.pc base t i + 4#64) v out w () (xs, ())
        (value v () (xs, ())) ∧ LocalAfter s N F m (size * count) use.writes rest out w := by
  subst len
  have start (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      (Place.reg r).address v = below s m := (enter.argAt ne 64).trans pointer
  obtain ⟨v, d, w, n, enter, go, log, next, path', snap', left, others, keeps⟩ :=
    callFrameAt (more := []) (blocks := []) (arrays := [⟨size, .reg r, .fixed xs.length, use⟩]) (F := F) (most := most) caller good det loaded live ok back
      (fun _ _ => worksAt cert) (fun _ h => nomatch h) saves cursor path snap now sep room fit whole lane sp () (xs, ()) numbers
      (fun v enter => ⟨trivial, localGiven (c := ⟨size, .reg r, .fixed xs.length, use⟩) enter room (by omega) sz unit even rfl ne pointer rfl reads, trivial⟩) (fun _ => 0)
      (fun v enter j hj => by
        have hj : j < 1 := hj
        obtain rfl : j = 0 := by omega
        refine ⟨Nat.succ_pos _, fun _ => rfl, fun q h => ?_⟩
        have h : Claim.bytes ((Place.reg r).address v) (size * xs.length) q := h
        rw [start v enter] at h
        obtain ⟨j, hj, rfl⟩ := h
        refine ⟨F - m + j, by show F - m + j < F; omega, ?_⟩
        show below s m + _ = below s F + _
        rw [below_up room (m := m) (by omega), below_up room (m := F) (by omega), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 2
        omega)
      (fun v enter a b ha hb lt _ => by
        have hb : b < 1 := hb
        omega)
  refine ⟨v, d, w, n, enter, go, log, next, path', snap', left, LocalAfter.slots room (by omega) (by omega) sz others fun j hj q h far => ?_⟩
  refine keeps j hj q h fun a ha same wr => ?_
  have ha : a < 1 := ha
  obtain rfl : a = 0 := by omega
  show ¬ Claim.bytes ((Place.reg r).address v) (size * xs.length) q
  rw [start v enter]
  exact far same.symm wr
end Call
/-! ## Single slots of any width: the facts that a generator carries from block to block -/
/-- `n` bytes of the own frame, `k` bytes above the lowest lent byte, hold `x`. For n = 8 this is `Joint.Slot`. -/
abbrev Cell (s : State) (N : Nat) (V : Bytes) (k n : Nat) (x : BitVec (n * 8)) : Prop := wordView V (below s N + BitVec.ofNat 64 k) n x

theorem cell_of_store {p : BitVec 64} {k n : Nat} {d v : BitVec (n * 8)} (loc : p = below s N + BitVec.ofNat 64 k)
    (view : U = patch V p n fun j => d.extractLsb' (8 * j) 8) (data : d = v) (small : n ≤ 2^64) : Cell s N U k n v := by
  subst loc view
  exact stored_view V _ n data small
/-- A part of what was stored, for example one of two zeros that one `str xzr` writes. -/
theorem cell_part {k n d m j : Nat} {x : BitVec (n * 8)} {z : BitVec (m * 8)} (whole : Cell s N V k n x) (fit : d + m ≤ n)
    (e : x.extractLsb' (8 * d) (m * 8) = z) (sum : j = k + d) : Cell s N V j m z := by
  subst e sum
  intro i hi
  have at' := whole (d + i) (by omega)
  show V (below s N + BitVec.ofNat 64 (k + d) + BitVec.ofNat 64 i) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc]
  refine at'.trans (congrArg some ?_)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb']
  have a : 8 * i + j < m * 8 := by omega
  simp [hj, a, Nat.mul_add, Nat.add_assoc]
theorem cell_keep {p : BitVec 64} {k n j size : Nat} {x : BitVec (n * 8)} (cell : Cell s N V k n x) (away : k + n ≤ j ∨ j + size ≤ k)
    (small : k + n ≤ 2^55 ∧ j + size ≤ 2^55) (loc : p = below s N + BitVec.ofNat 64 j) {g : Nat → BitVec 8} (view : U = patch V p size g) :
    Cell s N U k n x := by
  subst loc view
  refine Versions.wordView.carry cell ((Versions.Effect.ofPatch V _ size g).keep fun i hi => ?_)
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega
/-- A store into the caller's struct leaves the slot. -/
theorem cell_beside {b : Block} {p : BitVec 64} {k n off size : Nat} {x : BitVec (n * 8)} (cell : Cell s N V k n x)
    (clear : Apart (b.base s) b.size (below s N) N) (small : k + n ≤ N) (loc : p = b.base s + BitVec.ofNat 64 off)
    (fit : off + size ≤ b.size) {g : Nat → BitVec 8} (view : U = patch V p size g) : Cell s N U k n x := by
  subst loc view
  refine Versions.wordView.carry cell fun i hi => Versions.Effect.ofPatch V _ size g _ ?_
  have far := clear (k + i) (by omega)
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at far ⊢
  omega
/-- A slot over a call that hands on the caller's struct: from what `callStruct` says about every frame. -/
theorem cell_call {out w : StateSnap} {k n F d off : Nat} {x : BitVec (n * 8)}
    (kept : ∀ (ps : List Part) (y : Contents ps), Inside F ps → BlockHolds s (frame F ps) out.V y → BlockHolds s (frame F ps) w.V y)
    (cell : Cell s N out.V k n x) (sum : d + F = N) (at' : d + off = k) (fit : off + n ≤ F) : Cell s N w.V k n x := by
  have base : (frame F []).base s + BitVec.ofNat 64 off = below s N + BitVec.ofNat 64 k := by
    subst sum at'
    show s.regs.SP_EL0 - BitVec.ofNat 64 F + _ = s.regs.SP_EL0 - BitVec.ofNat 64 (d + F) + _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have old : BlockHolds s (frame F [⟨off, n, 1, []⟩]) out.V ((#v[x], ()) : Contents [⟨off, n, 1, []⟩]) := by
    refine ⟨Holds.field ?_ trivial, fun h => nomatch h⟩
    show wordView out.V ((frame F []).base s + BitVec.ofNat 64 off) n x
    rw [base]
    exact cell
  have new : wordView w.V ((frame F []).base s + BitVec.ofNat 64 off) n x := (kept _ _ ?_ old).parts.1 0 Nat.one_pos
  · rw [base] at new
    exact new
  · intro p h
    obtain rfl := List.mem_singleton.mp h
    show off + n * 1 ≤ F
    omega
/-- `ldp w, w` and `ldp x, x` from two slots side by side. -/
theorem cell_two_w {p : BitVec 64} {k : Nat} {x y : BitVec 32} (room : StackGiven N E s) (loc : p = below s N + BitVec.ofNat 64 k) (fit : k + 8 ≤ N)
    (lo : Cell s N V k 4 x) (hi : Cell s N V (k + 4) 4 y) : ReadOK s V p 8 (Pair32.pair8 x y) :=
  localLoad room loc fit (Claim.Memory.two_words lo (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hi))
theorem cell_two_x {p : BitVec 64} {k : Nat} {x y : BitVec 64} (room : StackGiven N E s) (loc : p = below s N + BitVec.ofNat 64 k) (fit : k + 16 ≤ N)
    (lo : Cell s N V k 8 x) (hi : Cell s N V (k + 8) 8 y) : ReadOK s V p 16 (IsaWitness.Release.Export.SvebM1b.pair16 x y) :=
  localLoad room loc fit (WriteGen.two_longs lo (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hi))
/-- An address that a register holds: `m` bytes below the top, and an offset. -/
theorem local_at {q c : BitVec 64} {m k : Nat} (room : StackGiven N E s) (h : q = below s m) (le : m ≤ N)
    (sum : BitVec.ofNat 64 (N - m) + c = BitVec.ofNat 64 k) : q + c = below s N + BitVec.ofNat 64 k := by
  rw [h, below_up room le, BitVec.add_assoc, sum]
theorem local_is {q : BitVec 64} {m k : Nat} (room : StackGiven N E s) (h : q = below s N + BitVec.ofNat 64 k) (le : m ≤ N) (sum : k = N - m) :
    q = below s m := by
  rw [h, sum, ← below_up room le]
/-- The caller's struct over a call that had a buffer of the own frame only. -/
theorem struct_stays {b : Block} {x : Contents b.parts} (h : BlockHolds s b V x) (areas : Kept V U rest) (mem : (⟨true, b.base s, b.size⟩ : Area) ∈ rest)
    (inside : Inside b.size b.parts) : BlockHolds s b U x := by
  have same := areas _ mem
  exact ⟨Holds.carry same b.parts x inside h.parts, fun tight j hj pad => (same j hj).trans (h.padding tight j hj pad)⟩
end CertiFFI.Card.Entry.CallSafety.Joint
end
