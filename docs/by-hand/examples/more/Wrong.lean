/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.more.Proof
import CertiFFI.Card.Entry.CallSafety.JointClaimMoves
/-! Things that no proof about a call of `realloc` can do, whatever the program looks like. Each theorem says that a condition of the claim is false for the wrong step or the wrong ending. Beside each stands the right one, which is true. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace OpenDoor.more
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 16000
variable {E : Env} {s t u v d : State} {m : header.Held} {own : Own} {h : History} {r : Dealt} {V : Bytes} {q p : BitVec 64}

/-! ## Steps after a new block -/
/-- The old block is used after an answer with a block: a byte of it that is not in the new one is no memory that our steps may touch. -/
theorem uses_old (x0 : arg 64 v 0 = block s) (x1 : arg 64 v 1 = 64#64) (new : arg 64 t 0 ≠ 0#64) (hit : bytes (block s) 16 q) (out : ¬ bytes (arg 64 t 0) 64 q) (nz : block s ≠ 0#64) :
    ¬ touch s m (one v t r) q := by
  have took := (took_ (r := r) (t := t) x0 nz).trans (ite_eq_right new)
  have news := (news_ (r := r) (t := t) x1).trans (ite_eq_right new)
  rintro (⟨_, no⟩ | ⟨b, mem, inside⟩)
  · exact no ⟨_, List.mem_cons_self, hit⟩
  · rcases List.mem_append.mp mem with mem | mem
    · rw [news] at mem
      cases List.mem_singleton.mp mem
      exact out inside
    · rw [still_none took] at mem; cases mem
/-- RIGHT: a byte of the new block. -/
theorem uses_new (x1 : arg 64 v 1 = 64#64) (new : arg 64 t 0 ≠ 0#64) (hit : bytes (arg 64 t 0) 64 q) : touch s m (one v t r) q :=
  .inr ⟨(arg 64 t 0, 64), List.mem_append_left _ (by rw [news_ x1, ite_eq_right new]; exact List.mem_cons_self), hit⟩
/-- The old block is given back after an answer at another address: `free` asks for a block that is given out. -/
theorem frees_old (g : own.GoesOn [] ⟨0, v, t, r⟩ realloc.outside) (x0 : arg 64 v 0 = block s) (nz : block s ≠ 0#64) (new : arg 64 t 0 ≠ 0#64) (other : arg 64 t 0 ≠ block s)
    (y : arg 64 u 0 = block s) : ¬ own.OwesBlock (one v t r) u (.system (.takes 0)) := by
  rintro (null | ours)
  · exact nz (y.symm.trans null)
  · rcases g with ⟨null, _⟩ | ⟨⟨n, fresh⟩, _⟩
    · exact new null
    · obtain ⟨k, given, _⟩ := ours
      rw [y] at given
      rcases (fresh.given _ _).mp given with ⟨_, no⟩ | ⟨e, _⟩
      · exact no x0.symm
      · exact other e.symm
/-- RIGHT: the new block is given back. -/
theorem frees_new (g : own.GoesOn [] ⟨0, v, t, r⟩ realloc.outside) (new : arg 64 t 0 ≠ 0#64) (lib : ∀ q, own.bytes [] q ∨ own.Block [] (arg 64 v 0) q → own.whole q) (y : arg 64 u 0 = arg 64 t 0) :
    own.OwesBlock (one v t r) u (.system (.takes 0)) := by
  rcases g with ⟨null, _⟩ | ⟨⟨n, fresh⟩, _⟩
  · exact absurd null new
  · refine .inr ?_
    rw [y]
    exact ⟨n, (fresh.given _ _).mpr (.inr ⟨rfl, rfl⟩), fun q hit => lib q (fresh.outOf q hit)⟩

/-! ## Steps after NULL -/
/-- `p = realloc(p, n)` without a look at the answer, and then a store through p: after NULL no byte below address 8 is memory that our steps may touch, unless the stack lay there. -/
theorem writes_through_null (x0 : arg 64 v 0 = block s) (nz : block s ≠ 0#64) (aligned : (block s).toNat % 8 = 0) (x1 : arg 64 v 1 = 64#64) (null : arg 64 t 0 = 0#64)
    (low : (block s).toNat + 16 ≤ 2^55) {i : Nat} (lt : i < 8) (stack : ¬ bytes (below s 4624) 4624 (BitVec.ofNat 64 i)) : ¬ touch s m (one v t r) (BitVec.ofNat 64 i) := by
  have some_ : (block s).toNat ≠ 0 := fun e => nz (BitVec.eq_of_toNat_eq e)
  have off : ¬ bytes (block s) 16 (BitVec.ofNat 64 i) := by
    rintro ⟨j, hj, e⟩
    have e := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    omega
  have took := (took_ (r := r) (t := t) x0 nz).trans (ite_eq_left null)
  have news := (news_ (r := r) (t := t) x1).trans (ite_eq_left null)
  rintro (⟨⟨a, mem, hit⟩, _⟩ | ⟨b, mem, inside⟩)
  · rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact stack hit
      · obtain rfl := List.mem_singleton.mp mem
        exact off hit
    · cases mem
  · rcases List.mem_append.mp mem with mem | mem
    · rw [news] at mem; cases mem
    · rw [still_all took] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact off inside
/-- RIGHT: after NULL the old block can still be used. -/
theorem uses_kept (x0 : arg 64 v 0 = block s) (nz : block s ≠ 0#64) (null : arg 64 t 0 = 0#64) (hit : bytes (block s) 16 q) : touch s m (one v t r) q :=
  .inr ⟨(block s, 16), List.mem_append_right _ (by rw [still_all ((took_ x0 nz).trans (ite_eq_left null))]; exact List.mem_cons_self), hit⟩

/-! ## A function that also calls `free` and `malloc`: the same block, with these two beside `realloc` -/
def release : Assumption := { entry := .at_ 0x500000, room := 4608, calls := [], outside := .system (.takes 0), says := .library .free }
def alloc : Assumption := { entry := .at_ 0x600000, room := 4608, calls := [], outside := .system (.gives (.reg 0)), says := .library .malloc }
abbrev three : Header := { header with assumed := [realloc, release, alloc] }
/-- After NULL the old block is given back and then used: it is no memory that our steps may touch. -/
theorem uses_freed (x0 : arg 64 v 0 = block s) (nz : block s ≠ 0#64) (null : arg 64 t 0 = 0#64) (y : arg 64 u 0 = block s) (hit : bytes (block s) 16 q) (all : List Area) :
    ¬ three.scope all [(block s, 16)] [⟨1, u, d, r⟩, ⟨0, v, t, r⟩] q := by
  have mine : three.mine [(block s, 16)] [⟨1, u, d, r⟩, ⟨0, v, t, r⟩] = [] := by
    simp [Header.mine, Header.news, Header.still, Header.took, realloc, release, Call.gone, Call.new, Outside.takesBack, Outside.handsOut, x0, y, nz, null]
  rintro (⟨_, no⟩ | ⟨b, mem, _⟩)
  · exact no ⟨_, List.mem_cons_self, hit⟩
  · rw [mine] at mem; cases mem
/-- RIGHT: before it is given back it can be used. -/
theorem uses_before_free (x0 : arg 64 v 0 = block s) (nz : block s ≠ 0#64) (null : arg 64 t 0 = 0#64) (hit : bytes (block s) 16 q) (all : List Area) :
    three.scope all [(block s, 16)] [⟨0, v, t, r⟩] q := by
  refine .inr ⟨(block s, 16), ?_, hit⟩
  simp [Header.mine, Header.news, Header.still, Header.took, realloc, release, Call.gone, Call.new, Outside.takesBack, Outside.handsOut, x0, nz, null]
/-- `malloc` gave a block, `realloc` answered NULL, and the function returns without a word of the block: an ending that names no new block is false. -/
theorem forgets (some_ : arg 64 d 0 ≠ 0#64) (null : arg 64 t 0 = 0#64) : ¬ three.Tells [] [⟨0, v, t, r⟩, ⟨2, u, d, r⟩] t V [] [] := by
  intro tells
  unfold Header.Tells at tells
  rw [show three.allocates = true by rfl] at tells
  have e := tells.1.length_eq
  simp [Header.news, realloc, release, alloc, Call.gone, Call.new, Outside.takesBack, Outside.handsOut, some_, null] at e
/-- RIGHT: the ending names it, with the size that was asked for. -/
theorem names_it (some_ : arg 64 d 0 ≠ 0#64) (null : arg 64 t 0 = 0#64) (use : Usable t (arg 64 d 0) (arg 64 u 0).toNat) :
    three.Tells [] [⟨0, v, t, r⟩, ⟨2, u, d, r⟩] t V [⟨arg 64 d 0, List.replicate (arg 64 u 0).toNat none⟩] [] := by
  unfold Header.Tells
  rw [show three.allocates = true by rfl]
  refine ⟨?_, .refl _, ?_⟩
  · simp [Header.news, realloc, release, alloc, Call.gone, Call.new, Outside.takesBack, Outside.handsOut, some_, null, Size.of]
  · intro f mf
    obtain rfl := List.mem_singleton.mp mf
    refine ⟨by rw [List.length_replicate]; exact use, fun i b e => ?_⟩
    rw [List.getElem?_replicate] at e
    split at e <;> cases e

/-! ## The size -/
/-- `realloc` is never called with size 0: that is what our function owes. -/
theorem asks_for_nothing (zero : arg 64 v 1 = 0#64) : ¬ own.OwesBlock h v realloc.outside := by
  rintro ⟨some_, _⟩
  refine some_ ?_
  change (arg 64 v 1).toNat = 0
  rw [zero]; rfl
/-- RIGHT: another size, and a block that is given out. -/
theorem asks_for_some (some_ : arg 64 v 1 ≠ 0#64) (ours : own.Ours h (arg 64 v 0)) : own.OwesBlock h v realloc.outside :=
  ⟨fun e => some_ (BitVec.eq_of_toNat_eq e), .inr ours⟩

/-- RIGHT: NULL as the old block, with a size that is not 0. Then `realloc` works as `malloc`. -/
theorem asks_with_null (some_ : arg 64 v 1 ≠ 0#64) (null : arg 64 v 0 = 0#64) : own.OwesBlock h v realloc.outside :=
  ⟨fun e => some_ (BitVec.eq_of_toNat_eq e), .inl null⟩

/-! ## Endings -/
/-- Lengths of the new blocks and the addresses that are gone, as every true ending names them. -/
theorem named {fresh : List Fresh} {lost : List (BitVec 64)} (tells : header.Tells (blocks s m) h d V fresh lost) :
    (fresh.map fun f => (f.at_, f.bytes.length)).Perm (header.news h) ∧ lost.Perm ((header.gone (blocks s m) h).map (·.1)) := by
  unfold Header.Tells at tells
  rw [show header.allocates = true by rfl] at tells
  exact ⟨tells.1, tells.2.1⟩
/-- After a new block the ending leaves out that the old one is gone. -/
theorem not_named_gone (x0 : arg 64 v 0 = block s) (nz : block s ≠ 0#64) (new : arg 64 t 0 ≠ 0#64) (fresh : List Fresh) : ¬ header.Tells (blocks s m) (one v t r) d V fresh [] := by
  intro tells
  have e := (named tells).2.length_eq
  rw [gone_all ((took_ x0 nz).trans (ite_eq_right new))] at e
  cases e
/-- After NULL the ending says that the old block is gone. -/
theorem named_gone_after_null (x0 : arg 64 v 0 = block s) (nz : block s ≠ 0#64) (null : arg 64 t 0 = 0#64) (fresh : List Fresh) : ¬ header.Tells (blocks s m) (one v t r) d V fresh [block s] := by
  intro tells
  have e := (named tells).2.length_eq
  rw [gone_none ((took_ x0 nz).trans (ite_eq_left null))] at e
  cases e
/-- After NULL the ending names the old block as a new one, with the new size or any other. -/
theorem named_new_after_null (x1 : arg 64 v 1 = 64#64) (null : arg 64 t 0 = 0#64) (f : Fresh) (lost : List (BitVec 64)) : ¬ header.Tells (blocks s m) (one v t r) d V [f] lost := by
  intro tells
  have e := (named tells).1.length_eq
  rw [news_ x1, ite_eq_left null] at e
  cases e
/-- The block became smaller, 8 bytes, and the ending names all 16 old bytes. -/
theorem keeps_all_after_less (x1 : arg 64 v 1 = 8#64) (new : arg 64 t 0 ≠ 0#64) {p : BitVec 64} {bs : List (Option (BitVec 8))} (sixteen : bs.length = 16) (lost : List (BitVec 64)) :
    ¬ header.Tells (blocks s m) (one v t r) d V [⟨p, bs⟩] lost := by
  have news : header.news (one v t r) = [(arg 64 t 0, 8)] := by
    change (if arg 64 t 0 = 0#64 then [] else [(arg 64 t 0, (arg 64 v 1).toNat)]) ++ [] = _
    rw [x1, List.append_nil, ite_eq_right new]; rfl
  intro tells
  have e := (named tells).1
  rw [news, List.map_singleton] at e
  have e := congrArg Prod.snd (List.singleton_perm_singleton.mp e)
  change bs.length = 8 at e
  omega
/-- RIGHT: the block became smaller, and the ending names 8 bytes. -/
theorem keeps_fewer (x0 : arg 64 v 0 = block s) (x1 : arg 64 v 1 = 8#64) (nz : block s ≠ 0#64) (new : arg 64 t 0 ≠ 0#64) (use : Usable d (arg 64 t 0) 8) :
    header.Tells (blocks s m) (one v t r) d V [⟨arg 64 t 0, List.replicate 8 none⟩] [block s] := by
  have news : header.news (one v t r) = [(arg 64 t 0, 8)] := by
    change (if arg 64 t 0 = 0#64 then [] else [(arg 64 t 0, (arg 64 v 1).toNat)]) ++ [] = _
    rw [x1, List.append_nil, ite_eq_right new]; rfl
  unfold Header.Tells
  rw [show header.allocates = true by rfl]
  refine ⟨by rw [news]; exact .refl _, by rw [gone_all ((took_ x0 nz).trans (ite_eq_right new))]; exact .refl _, ?_⟩
  intro f mf
  obtain rfl := List.mem_singleton.mp mf
  refine ⟨use, fun i b e => ?_⟩
  change (List.replicate 8 none)[i]? = _ at e
  rw [List.getElem?_replicate] at e
  split at e <;> cases e
/-- RIGHT, for the first three: after a new block of 64 bytes the ending names it with 64 bytes, and the old one as gone; after NULL it names nothing. The proof of `more` shows both. -/
theorem right_endings (x0 : arg 64 v 0 = block s) (x1 : arg 64 v 1 = 64#64) (nz : block s ≠ 0#64) :
    (arg 64 t 0 = 0#64 → header.Tells (blocks s m) (one v t r) d V [] []) ∧
      (arg 64 t 0 ≠ 0#64 → Usable d (arg 64 t 0) 64 → header.Tells (blocks s m) (one v t r) d V [⟨arg 64 t 0, List.replicate 64 none⟩] [block s]) := by
  refine ⟨fun null => ?_, fun new use => ?_⟩ <;> unfold Header.Tells <;> rw [show header.allocates = true by rfl]
  · exact ⟨by rw [news_ x1, ite_eq_left null]; exact .refl _, by rw [gone_none ((took_ x0 nz).trans (ite_eq_left null))]; exact .refl _, nofun⟩
  · refine ⟨by rw [news_ x1, ite_eq_right new]; exact .refl _, by rw [gone_all ((took_ x0 nz).trans (ite_eq_right new))]; exact .refl _, ?_⟩
    intro f mf
    obtain rfl := List.mem_singleton.mp mf
    refine ⟨use, fun i b e => ?_⟩
    change (List.replicate 64 none)[i]? = _ at e
    rw [List.getElem?_replicate] at e
    split at e <;> cases e
/-! ## What nobody knows of the new block
`Can`: an answer that the description of `realloc` allows, for a call with the caller's block that comes back at `t`. Wherever 64 bytes fit, such an answer exists, with any bytes behind the old ones. So a proof that relies on one address, or on the bytes behind the old ones, would need something false. -/
def Can (E : Env) (own : Own) (v t : State) : Prop :=
  Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ Joint.Kept realloc.outside header.signs .call (realloc.contract () header.caller 0 own []) E realloc.room v t own [] ∧
    (Giving.pool own []).Allowed own.errno ⟨0, v, t, .none⟩ 64 realloc.outside ∧ arg 64 t 0 ≠ 0#64
theorem answers (safe : E.Safe) (owed : Owed E s realloc.entry .call (realloc.entry.start 0 s) realloc.room v) (x1 : arg 64 v 1 = 64#64) (noNull : ∀ n, ¬ own.given [] 0 n)
    (sixteen : ∀ n, own.given [] (arg 64 v 0) n → n = 16) (fit : Fitting E (fun q => own.bytes [] q ∨ own.Block [] (arg 64 v 0) q) own.errno v p 64) (rest : Nat → BitVec 8) :
    ∃ t, Can E own v t ∧ arg 64 t 0 = p ∧ ∀ i < 64, 16 ≤ i → memory t (p + BitVec.ofNat 64 i) = some (rest i) := by
  classical
  let before (i : Nat) := memory v (arg 64 v 0 + BitVec.ofNat 64 i)
  let copy (i : Nat) := i < 16 ∧ (before i).isSome = true
  let source (i : Nat) := if copy i then before i else some (rest i)
  have total (i) (_ : i < 64) : (source i).isSome := by
    unfold source
    split
    · next yes => exact yes.2
    · rfl
  obtain ⟨W, writes, same, get⟩ := Giving.fill fit source total
  let g := v.regs.gpr.set 0 p
  have high : PreservesHigh v g := by
    intro j hj ge
    simp [g, show 0 ≠ j by omega]
  obtain ⟨t, r, _⟩ := PossibleReturn.realize safe owed writes high
  have first : t.regs.gpr[0] = p := by rw [r.regs]; simp [g]
  have x0 : arg 64 t 0 = p := first
  obtain ⟨use, bytes⟩ := get t r.mem r.walk
  have size : (Size.reg 1).of v = 64 := by show (arg 64 v 1).toNat = 64; rw [x1]; rfl
  have ne : arg 64 t 0 ≠ 0 := x0 ▸ fit.some
  refine ⟨t, ⟨r.returned, .of_quiet _ r.returned r.kernel (r.kept_quiet ?_ ?_ header.signs own [] realloc.room), ?_, ne⟩, x0, fun i hi old => ?_⟩
  · intro q _ no
    apply same q
    rintro (lib | block)
    · exact no (.inl lib)
    · refine no (.inr ⟨?_, block⟩)
      obtain ⟨n, given, _⟩ := block
      intro zero
      rw [zero] at given
      exact noNull n given
  · refine ⟨trivial, ?_, vector_control r.fpcr r.enabled header.vectors⟩
    intro j hj
    exact absurd hj List.not_mem_nil
  · show Heap.Allowed _ _ _ _ (.system (.moves 0 (.reg 1)))
    simp only [Heap.Allowed, ite_eq_right ne]
    rw [size]
    refine ⟨Giving.fits (L := (Giving.pool own []).put (arg 64 v 0)) fit x0 use, fun n given i hi read => ?_⟩
    have yes : copy i := ⟨by have := sixteen n given; omega, read⟩
    rw [x0, bytes i (by omega)]
    exact ite_eq_left yes
  · rw [bytes i hi]
    exact ite_eq_right fun yes => absurd yes.1 (by omega)
section
variable (safe : E.Safe) (owed : Owed E s realloc.entry .call (realloc.entry.start 0 s) realloc.room v) (x1 : arg 64 v 1 = 64#64) (noNull : ∀ n, ¬ own.given [] 0 n) (sixteen : ∀ n, own.given [] (arg 64 v 0) n → n = 16)
include safe owed x1 noNull sixteen
/-- The ending says what stands behind the old bytes: whatever it says of the byte 16, an answer with another byte is allowed. -/
theorem relies_on_rest (fit : Fitting E (fun q => own.bytes [] q ∨ own.Block [] (arg 64 v 0) q) own.errno v p 64) (b : BitVec 8) :
    ¬ ∀ t, Can E own v t → memory t (arg 64 t 0 + 16#64) = some b := by
  intro all
  obtain ⟨t, can, x0, rest⟩ := answers safe owed x1 noNull sixteen fit (fun _ => ~~~b)
  have e := all t can
  rw [x0, rest 16 (by decide) (by decide)] at e
  have e := Option.some.inj e
  bv_omega
/-- The ending says that the new block stands at another address: where 64 bytes fit at the old one, that address is an answer. -/
theorem says_another (fit : Fitting E (fun q => own.bytes [] q ∨ own.Block [] (arg 64 v 0) q) own.errno v (arg 64 v 0) 64) : ¬ ∀ t, Can E own v t → arg 64 t 0 ≠ arg 64 v 0 := by
  intro all
  obtain ⟨t, can, x0, _⟩ := answers safe owed x1 noNull sixteen fit (fun _ => 0)
  exact all t can x0
/-- The ending says that the new block stands at the old address: where 64 bytes fit somewhere else, that address is an answer, too. -/
theorem says_the_same (fit : Fitting E (fun q => own.bytes [] q ∨ own.Block [] (arg 64 v 0) q) own.errno v p 64) (other : p ≠ arg 64 v 0) : ¬ ∀ t, Can E own v t → arg 64 t 0 = arg 64 v 0 := by
  intro all
  obtain ⟨t, can, x0, _⟩ := answers safe owed x1 noNull sixteen fit (fun _ => 0)
  exact other (x0.symm.trans (all t can))
end
/-- RIGHT: the old bytes, as far as they could be read at the call, stand at the start of the new block. -/
theorem keeps_old_bytes {t : State} (can : Can E own v t) (x1 : arg 64 v 1 = 64#64) (given : own.given [] (arg 64 v 0) 16) {i : Nat} (hi : i < 16) (read : (memory v (arg 64 v 0 + BitVec.ofNat 64 i)).isSome = true) :
    memory t (arg 64 t 0 + BitVec.ofNat 64 i) = memory v (arg 64 v 0 + BitVec.ofNat 64 i) := by
  have ok : Heap.Allowed (Giving.pool own []) own.errno ⟨0, v, t, .none⟩ 64 (.system (.moves 0 (.reg 1))) := can.2.2.1
  have size : (Size.reg 1).of v = 64 := by show (arg 64 v 1).toNat = 64; rw [x1]; rfl
  have ne : arg 64 t 0 ≠ 0 := can.2.2.2
  simp only [Heap.Allowed, ite_eq_right ne] at ok
  exact ok.2 16 given i (by rw [size]; omega) read

/-! ## A block that `handed` doesn't name -/
/-- Without a block handed over nothing outside the library's memory is given out at the start: then our function doesn't owe `realloc` too little, it can't call it with this block at all. -/
theorem not_handed (starts : own.Starts []) (tidy : own.Tidy []) (x0 : arg 64 v 0 = block s) (nz : block s ≠ 0#64) : ¬ own.OwesBlock [] v realloc.outside := by
  rintro ⟨_, null | ⟨n, given, whole⟩⟩
  · exact nz (x0.symm.trans null)
  · have at_ : Claim.bytes (arg 64 v 0) n (arg 64 v 0) := ⟨0, (tidy.pos _ _ given).2, by simp⟩
    exact tidy.out _ _ given _ at_ ((starts _).mp (whole _ at_))
/-- RIGHT: `handed` names it, and it is given out at the start. -/
theorem handed_over (starts : own.Starts [(block s, 16)]) (given : own.given [] (block s) 16) (x0 : arg 64 v 0 = block s) (x1 : arg 64 v 1 = 64#64) : own.OwesBlock [] v realloc.outside := by
  refine ⟨by show (arg 64 v 1).toNat ≠ 0; rw [x1]; decide, .inr ⟨16, x0 ▸ given, fun q hit => (starts q).mpr (.inr ⟨_, List.mem_cons_self, 16, given, x0 ▸ hit⟩)⟩⟩
end OpenDoor.more
end
