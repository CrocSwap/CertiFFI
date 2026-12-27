/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointPathBlocks

/-! A call of a function with the certificate `Works`, from ANY state of the caller. `out` is the caller's snapshot before
the BL. The caller, or an earlier callee, may have written its structs since its entry `s`: `BlockHolds s b out.V z` says what
struct `b` holds now. After the call `updated` gives `BlockHolds` again, but only for a whole struct handed on with the same
fields. For a part or another layout, `wrote` gives the callee's view, and `updatedPart` in CallBlocks.lean leads back.
Not covered: `loose` or `fill` blocks of the caller, and structs in the caller's own frame. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Versions (Apart SameOn)
open IsaWitness.Release.Export.KitMem (Untagged)
open Claim (Code Loaded only)
open Claim.Memory
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {base target pc : BitVec 64}
  {t : Listing.Text} {width : Nat → Nat} {i k : Nat} {f : Code} {reaches : List Code}
  {s u v : State} {out w : StateSnap} {V U : Bytes} {b : Block}

/-! ## Before the call -/

/-- The callee may write where the caller may. -/
theorem writeGrantAt {fs : List Code} {next p : BitVec 64} {size : Nat} (enter : Entry E target pc s out v)
    (h : Access.WriteGrant E s p size) : Access.WriteGrant (only E fs next) v p size :=
  ⟨⟨h.low, fun j hj => enter.regs.walks.normal (h.normal j hj)⟩, fun j hj => (h.byte j hj).carry enter.regs.walks, h.inW⟩

/-- A byte in a field that holds something is there. -/
theorem holdsPresent {p : BitVec 64} : (ps : List Part) → (x : Contents ps) → Claim.Memory.Holds V p ps x →
    ∀ j, inPart ps j → (V (p + BitVec.ofNat 64 j)).isSome
  | [], _, _, _, h => by
    obtain ⟨_, mem, _⟩ := h
    exact absurd mem List.not_mem_nil
  | q :: ps, x, h, j, inside => by
    obtain ⟨r, mem, lo, hi⟩ := inside
    rcases List.mem_cons.mp mem with rfl | mem
    · have pos : 0 < r.size := by
        rcases Nat.eq_zero_or_pos r.size with zero | pos
        · rw [zero, Nat.zero_mul] at hi
          omega
        · exact pos
      have index : (j - r.offset) / r.size < r.count := Nat.div_lt_of_lt_mul (by omega)
      have lane : (j - r.offset) % r.size < r.size := Nat.mod_lt _ pos
      have sum := Nat.div_add_mod (j - r.offset) r.size
      have byte := h.1 _ index _ lane
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        (by omega : r.offset + r.size * ((j - r.offset) / r.size) + (j - r.offset) % r.size = j)] at byte
      rw [byte]
      rfl
    · exact holdsPresent ps x.2 h.2 j ⟨r, mem, lo, hi⟩

/-- Every byte of the struct is there now, also its padding. -/
theorem blockPresent {z : Contents b.parts} (now : BlockHolds s b V z) (grant : Access.ReadGrant s (b.base s) b.size)
    (tight : b.loose = false) : ∀ j < b.size, (V (b.base s + BitVec.ofNat 64 j)).isSome := by
  classical
  intro j hj
  by_cases inside : inPart b.parts j
  · exact holdsPresent b.parts z now.parts j inside
  · rw [now.padding tight j hj inside]
    exact grant.present j hj

/-- The struct, or a part of it from byte `off` on, for a callee with the certificate `Works`, which reads or updates it.
`c` is the CALLEE's layout and `y` what THESE fields hold now, before the BL. A callee that writes needs a caller that may. -/
theorem passNow {x z : Contents b.parts} {c : Block} {y : Contents c.parts} {off r : Nat} {fs : List Code} {next : BitVec 64}
    (enter : Entry E target pc s out v) (given : BlockGiven b E s x) (use : b.use = .read ∨ b.use = .update)
    (now : BlockHolds s b out.V z) (tight : b.loose = false) (may : c.use ≠ .read → b.use ≠ .read)
    (place : c.place = .reg r) (ne : r ≠ 30) (pointer : Claim.reg 64 out.g r = b.base s + BitVec.ofNat 64 off)
    (fit : off + c.size ≤ b.size) (unit : b.align % c.align = 0) (lane : off % c.align = 0)
    (inside : ∀ q ∈ c.parts, q.offset + q.size * q.count ≤ c.size)
    (holds : Claim.Memory.Holds out.V (b.base s + BitVec.ofNat 64 off) c.parts y) (valid : Valid c.parts y) :
    BlockGiven c (only E fs next) v y := by
  have low := given.low
  have grant := (given.read use).1
  have start : (b.base s + BitVec.ofNat 64 off).toNat = (b.base s).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have some : (b.base s).toNat ≠ 0 := fun zero => given.some (BitVec.eq_of_toNat_eq zero)
  have at' : c.base v = b.base s + BitVec.ofNat 64 off := by
    rw [Block.base, place]
    exact (enter.argAt ne 64).trans pointer
  have there : ∀ j < c.size, (out.V (b.base s + BitVec.ofNat 64 off + BitVec.ofNat 64 j)).isSome := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact blockPresent now grant tight _ (by omega)
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_, valid⟩, fun writes => ?_⟩
  · rw [at']
    intro zero
    have e := congrArg BitVec.toNat zero
    rw [start] at e
    have z : (0 : BitVec 64).toNat = 0 := rfl
    omega
  · rw [at', start]
    omega
  · rw [at', start]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero unit) (Nat.dvd_of_mod_eq_zero given.aligned)) (Nat.dvd_of_mod_eq_zero lane))
  · rw [at']
    exact grantAt enter (grant.sub off c.size fit).toNormal there
  · rw [at']
    exact holdsAt enter (by rw [start]; omega) c.parts y inside holds
  · rw [at']
    exact writeGrantAt enter ((given.write (may writes)).sub off c.size fit)

/-! ## After the call -/

/-- The end of a callee with the certificate `Works`, seen by the caller. -/
theorem Left.ofEnd {blocks : List Block} {arrays : List ArrayArg} {answer : Answer} {results : List RegBits} {free18 : Bool}
    {kept n : Nat} {next : BitVec 64} {xs : Ins blocks} {ys : Rows arrays} {d : State}
    {value : answer.Value × Outs blocks × Results arrays} (enter : Entry E target pc s out v) (link : pc + 4#64 = next)
    (saves : kept ≤ 30)
    (done : ∃ g V, atState v g v.regs.SP_EL0 none V d ∧ KeptAbi free18 kept v g ∧
      answer.Holds v g value.1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧
      OthersUnchanged v (calleeAreas blocks arrays n v xs ys) V ∧
      BlocksAfter v V blocks xs value.2.1 ∧ ArraysAfter v V arrays ys value.2.2) :
    ∃ w, atSnap s w d ∧ Left blocks arrays answer results free18 kept n next v out w xs ys value := by
  subst link
  obtain ⟨g, V, last, saved, res, ranges, others, blocksAfter, arraysAfter⟩ := done
  obtain ⟨w, after, regs, sp, flags, low, high⟩ := seen enter last
  subst regs
  refine ⟨w, after, sp, flags, res, ranges, ?_, ?_, ?_, V, low, blocksAfter, arraysAfter⟩
  · intro j hj le ne free
    refine Eq.trans ?_ (enter.regs.regs j hj ne)
    cases free18
    · exact saved j hj le
    · exact saved j hj le (free rfl)
  · refine Eq.trans ?_ enter.regs.link
    cases free18
    · exact saved 30 (by decide) saves
    · exact saved 30 (by decide) saves (by decide)
  · intro q far
    by_cases plain : Untagged q
    · exact (low q plain).trans ((others q far).trans (enter.memoryAt plain))
    · exact high q plain

/-- `callWorks` for a callee whose certificate names no number of instructions. `n` does not count the BL. -/
theorem callWorksSome {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)}
    {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (cert : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack none value)
    (saves : kept ≤ 30) (xs : Ins blocks) (ys : Rows arrays)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Supplied blocks arrays inputs meet allowed stack (only E (f :: reaches) (Layout.pc base t i + 4#64)) v xs ys)
    (inside : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys) q → scope q) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E (n + 1) u d ∧ Recorded plan E scope (n + 1) u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys
        (value v xs ys) := by
  obtain ⟨v, d, n, enter, done, body, log, atNext⟩ :=
    callSome caller good det loaded live ok back cursor path snap (scope := scope)
      (Post := fun v z => ∃ g V, atState v g v.regs.SP_EL0 none V z ∧ KeptAbi free18 kept v g ∧
        answer.Holds v g (value v xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧
        OthersUnchanged v (calleeAreas blocks arrays (stack v xs ys) v xs ys) V ∧
        BlocksAfter v V blocks xs (value v xs ys).2.1 ∧ ArraysAfter v V arrays ys (value v xs ys).2.2) (by
      intro v enter low link
      have h := given v enter
      obtain ⟨m, d, run, log, rest⟩ := cert plan (only E (f :: reaches) (Layout.pc base t i + 4#64)) v
        (Claim.only_loaded loaded) (Claim.only_safe good back) (Claim.only_det det) (Claim.only_at live enter.regs.cursor)
        h.numbers xs h.structs ys h.rows h.permitted h.lent h.apart low link
      exact ⟨m, d, run, log.widen (inside v enter), rest⟩)
  obtain ⟨w, after, left⟩ := Left.ofEnd enter rfl saves done
  exact ⟨v, d, w, n, enter, body, log, atNext, after, left⟩

/-- Bytes apart from every area that the callee may write, its stack included, are as before the call. -/
theorem Left.away {blocks : List Block} {arrays : List ArrayArg} {answer : Answer} {results : List RegBits} {free18 : Bool}
    {kept n : Nat} {next : BitVec 64} {xs : Ins blocks} {ys : Rows arrays}
    {value : answer.Value × Outs blocks × Results arrays}
    (h : Left blocks arrays answer results free18 kept n next v out w xs ys value) {p : BitVec 64} {size : Nat}
    (apart : ∀ a ∈ calleeAreas blocks arrays n v xs ys, a.written = true → a.size ≤ 2^64 ∧ Apart a.start a.size p size) :
    SameOn out.V w.V p size := by
  intro j hj
  refine h.others _ fun a mem written => ?_
  obtain ⟨small, sep⟩ := apart a mem written
  rintro ⟨m, hm, e⟩
  have d := sep j hj
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at d
  have := Nat.mod_le m (2^64)
  omega

/-- A struct whose bytes are as before holds what it held. Use it for the caller's other structs, and also for the same struct
if the callee only read it. -/
theorem holdsSame {z : Contents b.parts} (now : BlockHolds s b V z) (same : SameOn V U (b.base s) b.size)
    (inside : Inside b.size b.parts) : BlockHolds s b U z :=
  ⟨Holds.carry same b.parts z inside now.parts, fun tight j hj pad => (same j hj).trans (now.padding tight j hj pad)⟩

/-- What a struct that the callee has updated holds in the caller's next snapshot, in the CALLEE's layout: its fields hold
the model's new contents, its padding is as before the call. `eq` and `after` come from `Left.written`. -/
theorem wrote {c : Block} {y : Contents c.parts} {p : BitVec 64} (enter : Entry E target pc s out v)
    (after : WrittenBlock v c V y) (eq : ∀ q, Untagged q → w.V q = V q) (at' : c.base v = p) (low : p.toNat + c.size ≤ 2^55)
    (inside : Inside c.size c.parts) (tight : c.loose = false) :
    Claim.Memory.Holds w.V p c.parts y ∧
      ∀ j < c.size, ¬ inPart c.parts j → w.V (p + BitVec.ofNat 64 j) = out.V (p + BitVec.ofNat 64 j) := by
  subst at'
  have plain : ∀ j < c.size, Untagged (c.base v + BitVec.ofNat 64 j) := by
    intro j hj
    refine CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨Holds.carry (fun j hj => eq _ (plain j hj)) c.parts y inside after.1, fun j hj pad => ?_⟩
  exact (eq _ (plain j hj)).trans ((after.2.2 tight j hj pad).trans (enter.memoryAt (plain j hj)))

/-- The whole struct, updated by a callee with the SAME fields: the caller's struct holds the model's new contents. -/
theorem updated {place : Place} {use : Use} {null : Bool} {y z : Contents b.parts} (enter : Entry E target pc s out v)
    (now : BlockHolds s b out.V z)
    (after : WrittenBlock v ⟨place, b.size, b.align, b.parts, use, null, false⟩ V y) (eq : ∀ q, Untagged q → w.V q = V q)
    (at' : place.address v = b.base s) (low : (b.base s).toNat + b.size ≤ 2^55) (inside : Inside b.size b.parts) :
    BlockHolds s b w.V y := by
  obtain ⟨fields, padding⟩ := wrote enter after eq at' low inside rfl
  exact ⟨fields, fun tight j hj pad => (padding j hj pad).trans (now.padding tight j hj pad)⟩

end CertiFFI.Card.Entry.CallSafety.PathCall
end
