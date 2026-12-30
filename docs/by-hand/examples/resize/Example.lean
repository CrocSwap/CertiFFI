/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.resize.Machine
import CertiFFI.Card.Entry.CallSafety.JointClaimMoves
/-! The certificate of `resize`, and the two theorems about answers: `alloc` can give a block (`gives_at_0`), and `renew` can give a larger or smaller one for a REAL old block (`moves_at_1`).
ASSUMED and compared with no code: what the header says of `alloc`, `renew` and `release`, and that the three belong to one allocator. No theorem here says that a real allocator gives a block in these calls. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace OpenDoor.resize.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Steps.resize (site)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
variable {c : Fin 3} {own : Own}

/-! ## The memory of the allocator -/
def begin_ (c : Fin 3) : Own where
  bytes := fun _ q => bytes 0x100000040#64 32 q
  errno := 0x100000040#64
  given := fun _ p m => c ≠ 0 ∧ p = 0x100000030#64 ∧ m = 16
  whole := fun q => bytes 0x100000040#64 32 q ∨ (c ≠ 0 ∧ bytes 0x100000030#64 16 q)
  comes := fun _ _ _ _ => False
theorem lies {a n : Nat} {q : BitVec 64} (small : a + n < 2^64) : bytes (BitVec.ofNat 64 a) n q → a ≤ q.toNat ∧ q.toNat < a + n := by
  rintro ⟨i, hi, rfl⟩
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
theorem tidy : (begin_ c).Tidy [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p m ⟨_, rfl, rfl⟩; decide
  · rintro p m k ⟨_, _, rfl⟩ ⟨_, _, rfl⟩; rfl
  · rintro p m ⟨_, rfl, rfl⟩ q a b
    have := lies (a := 0x100000030) (n := 16) (by decide) a
    have := lies (a := 0x100000040) (n := 32) (by decide) b
    omega
  · rintro p m p' k ⟨_, rfl, _⟩ ⟨_, rfl, _⟩ ne; exact absurd rfl ne
theorem fair : (Says.described takesOne).Fair user := by
  refine ⟨nofun, fun _ _ _ => ⟨⟨⟨(), (), ⟨(), (), (), (), (), ()⟩, []⟩, rfl⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩, fun _ _ _ _ _ _ _ _ _ _ _ => ⟨?_, rfl⟩⟩
  rfl
theorem sound_ : ∀ a ∈ header.assumed, Assumption.sound header a = true := three (by decide +kernel) (by decide +kernel) (by decide +kernel)

structure Fits (c : Fin 3) (own : Own) : Prop where
  errno : own.errno = 0x100000040#64
  whole : ∀ q, own.whole q ↔ bytes 0x100000040#64 32 q ∨ (c ≠ 0 ∧ bytes 0x100000030#64 16 q)
  bytes_ : ∀ q, own.bytes [] q ↔ bytes 0x100000040#64 32 q
  given : ∀ p m, own.given [] p m ↔ c ≠ 0 ∧ p = 0x100000030#64 ∧ m = 16
  ag : assumesAlloc base (machine c) (first c) own (held c)
  ar : assumesRenew base (machine c) (first c) own (held c)
  ap : assumesGive base (machine c) (first c) own (held c)
theorem fits (c : Fin 3) : ∃ own, Fits c own := by
  obtain ⟨own, e, w, b, g, _, _, h, _⟩ := own_gives_new header models base (begin_ c) (machine c) (first c) sound_
    ⟨trivial, trivial, fair, trivial⟩ ⟨by decide, by decide⟩ (safe c) (available c)
    (three (fun told => absurd told (by decide)) (fun told => absurd told (by decide)) fun told => absurd told (by decide))
    (distinct c) (fun _ => tidy) (fun i hi => ⟨i, by omega, rfl⟩)
  have each := h (touch (first c) (held c))
  exact ⟨own, e, w, b, g, each.1 nofun, each.2.1 nofun, each.2.2.1 nofun⟩

theorem noBlock (z : c = 0) : block (held c) = [] := ite_eq_left (by rw [old_, before, ite_eq_left z]; rfl)
theorem oneBlock (z : c ≠ 0) : block (held c) = [(0x100000030#64, 16)] := by
  have e : before c = 0x100000030#64 := ite_eq_right z
  unfold block
  rw [old_, was_, e, show many c = 16 from ite_eq_right z, ite_eq_right (by decide)]
theorem Fits.starts (f : Fits c own) : own.Starts (block (held c)) := by
  by_cases z : c = 0
  · rw [noBlock z]
    intro q
    rw [f.whole, f.bytes_]
    exact ⟨fun h => h.elim id fun b => absurd z b.1, .inl⟩
  · rw [oneBlock z]
    intro q
    rw [f.whole, f.bytes_]
    refine or_congr Iff.rfl ⟨fun b => ⟨_, List.mem_singleton_self _, 16, (f.given _ _).mpr ⟨z, rfl, rfl⟩, b.2⟩, ?_⟩
    rintro ⟨b, mem, m, given, inside⟩
    cases List.mem_singleton.mp mem
    obtain ⟨_, _, rfl⟩ := (f.given _ _).mp given
    exact ⟨z, inside⟩
theorem Fits.range (f : Fits c own) {q : BitVec 64} (w : own.whole q) : 0x100000030 ≤ q.toNat ∧ q.toNat < 0x100000060 := by
  rcases (f.whole q).mp w with w | ⟨_, w⟩
  · have := lies (a := 0x100000040) (n := 32) (by decide) w; omega
  · have := lies (a := 0x100000030) (n := 16) (by decide) w; omega
theorem Fits.heap (f : Fits c own) : HeapGiven own (machine c) (block (held c)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun q w => ⟨q, ⟨?_, ?_⟩, rfl⟩⟩
  · intro p m h; exact tidy.pos p m ((f.given p m).mp h)
  · intro p m k h h'; exact tidy.one p m k ((f.given p m).mp h) ((f.given p k).mp h')
  · intro p m h q i o; exact tidy.out p m ((f.given p m).mp h) q i ((f.bytes_ q).mp o)
  · intro p m p' k h h'; exact tidy.apart p m p' k ((f.given p m).mp h) ((f.given p' k).mp h')
  · intro b mem
    by_cases z : c = 0
    · rw [noBlock z] at mem; cases mem
    · rw [oneBlock z] at mem
      cases List.mem_singleton.mp mem
      exact ⟨by decide, 16, by decide, by decide, (f.given _ _).mpr ⟨z, rfl, rfl⟩⟩
  · by_cases z : c = 0
    · rw [noBlock z]; decide
    · rw [oneBlock z]; decide
  · have := f.range w; omega
  · have := f.range w; omega
/-- The stack and the two structs lie away from the allocator's memory; the text lies in the block that is handed over. -/
theorem Fits.away (f : Fits c own) : AwayOr own 96 (first c) (block (held c)) (regions (first c) (held c)) := by
  have three_ : ∀ a ∈ ([⟨true, below (first c) 96, 96⟩, ⟨true, holder.base (first c), 16⟩, ⟨false, pool.base (first c), 24⟩] : List Memory.Area), ∀ q, bytes a.start a.size q → ¬ own.whole q := by
    rw [below_, holder_base, pool_base]
    intro a mem q i w
    have := f.range w
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · have := lies (a := 0x100000060) (n := 96) (by decide) i; omega
    · have := lies (a := 0x100000000) (n := 16) (by decide) i; omega
    · have := lies (a := 0x100000010) (n := 24) (by decide) i; omega
  have parts : regions (first c) (held c) = [⟨true, below (first c) 96, 96⟩, ⟨true, holder.base (first c), 16⟩, ⟨false, pool.base (first c), 24⟩] ++ [⟨false, before c, many c⟩] := by
    unfold regions; rw [text_at, length_, Nat.one_mul]; rfl
  rw [parts]
  by_cases z : c = 0
  · rw [noBlock z]
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · exact three_ a mem
    · cases List.mem_singleton.mp mem
      rw [show many c = 0 from ite_eq_left z]
      rintro q ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero _)
  · rw [oneBlock z]
    refine ⟨fun a mem => three_ a (by cases List.mem_singleton.mp mem; exact List.mem_cons_self), fun a mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact .inl (three_ a mem)
    · cases List.mem_singleton.mp mem
      refine .inr ⟨_, List.mem_singleton_self _, ?_⟩
      rw [show many c = 16 from ite_eq_right z, show before c = 0x100000030#64 from ite_eq_right z]
      exact fun q hit => hit
theorem Fits.facts (f : Fits c own) : Facts (machine c) (first c) own (held c) :=
  ⟨holder_given c, pool_given c, text_given c, room_ c, f.starts, f.heap, f.away, apart_ c, (allowed_ c).1,
    fun i => match i with | 0 => (allowed_ c).2.1 | 1 => (allowed_ c).2.2.1 | 2 => (allowed_ c).2.2.2⟩
theorem Fits.nf (f : Fits c own) : NoFar (accessPlan base) (calls base (first c) own) := noFar f.facts (by decide) only f.ag f.ar f.ap

/-! ## The calls come -/
theorem arrive {plan : AccessPlan} {base : BitVec 64} {E : Env} {s : State} {m : header.Held} {own : Own} {out : StateSnap} {d i n : Nat} {rn : BitVec 5}
    (a : Facts E s own m) (good : E.Safe) (det : CodeDet E.code) (here : At E (site (image base) 0) s) (nf : NoFar plan (calls base s own)) (pl : Place)
    (there : ∃ w, E.code ((Entry.behind pl).start base s) w) (at_ : site (image base) i = base + BitVec.ofNat 64 d)
    (path : RecordedContractN plan E (touch s m []) n (site (image base) 0) (site (image base) i) (atSnap s (initial s)) (atSnap s out))
    (site' : Through.Site E [(Entry.behind pl).start base s] s (site (image base) i) ((Entry.behind pl).start base s) rn 64 out) (L : Later own s out) :
    ∃ v, Through.Came E ((Entry.behind pl).start base s) (site (image base) i) s out v ∧
      Comes header.outside (calls base s own) own E s (.behind pl) .call (base + BitVec.ofNat 64 d) ((Entry.behind pl).start base s) [] v ∧
      Owed E s (.behind pl) .call ((Entry.behind pl).start base s) 64 v := by
  obtain ⟨u, _, cursor, snap, log⟩ := path s here (startSnap s)
  obtain ⟨v, jump, walk, regs, height, mem⟩ := Through.stepBlr good det site'.code there site'.hrn site'.reg cursor snap
  have e : Through.Came E ((Entry.behind pl).start base s) (site (image base) i) s out v := ⟨jump.there, walk, regs, height, mem⟩
  have st : StaysFor own.leaves s v := .ofWalks walk
  refine ⟨v, e, ⟨u, nf.passed (.start (s := s)) log, by rw [← at_]; exact cursor, jump, st⟩,
    ⟨jump.there, by change ∃ w, E.code v.regs.gpr[30] w; rw [e.link]; exact site'.resume, ?_, ?_⟩⟩
  · rw [height]; exact st.budget site'.stack fun q b => .inl (a.clear q (Library.lent_in L.sp b))
  · rw [height]; exact site'.level

def Used (c : Fin 3) (own : Own) (a : Assumption) (x : a.says.Model) : Prop :=
  ∃ j, ∃ d ∈ a.places j, ∃ h v,
    Comes header.outside (calls base (first c) own) own (machine c) (first c) a.entry j (base + BitVec.ofNat 64 d) (a.entry.start base (first c)) h v ∧
    Owed (machine c) (first c) a.entry j (a.entry.start base (first c)) a.room v ∧ (a.contract x header.caller base own h).Owes a.room (machine c) v ∧
    ∀ r, a.outside = .system (.takes r) → arg 64 v r ≠ 0#64
theorem comesAlloc (a : Facts (machine 0) (first 0) own (held 0)) (nf : NoFar (accessPlan base) (calls base (first 0) own)) : ∃ v,
    Through.Came (machine 0) (alloc.entry.start base (first 0)) (site (image base) 25) (first 0) (atAlloc (image base) (first 0) (held 0)) v ∧
    Comes header.outside (calls base (first 0) own) own (machine 0) (first 0) alloc.entry .call (base + BitVec.ofNat 64 0x484) (alloc.entry.start base (first 0)) [] v ∧
    Owed (machine 0) (first 0) alloc.entry .call (alloc.entry.start base (first 0)) 64 v ∧ (alloc.contract () header.caller base own []).Owes 64 (machine 0) v := by
  have nz : size (first 0) ≠ 0#64 := by rw [size_]; decide
  obtain ⟨v, e, comes, owed⟩ := arrive a (safe 0) (det 0) (entered 0) nf (.stored (.reg 1) 0) (available 0 alloc (List.mem_cons_self) nofun (a.hasAlloc base)).1 (at_alloc base)
    (wayAlloc a (loaded_ 0) (safe 0) (det 0) nz (by rw [old_]; decide)) (siteAlloc (base := base) a (loaded_ 0)) (laterAlloc own _ _ _)
  refine ⟨v, e, comes, owed, ⟨?_, trivial⟩, trivial⟩
  change (arg 64 v 1).toNat ≠ 0
  rw [(cameAlloc e).2]; exact pos nz
theorem comesRenew (a : Facts (machine 1) (first 1) own (held 1)) (nf : NoFar (accessPlan base) (calls base (first 1) own)) : ∃ v,
    Through.Came (machine 1) (renew.entry.start base (first 1)) (site (image base) 15) (first 1) (atRenew (image base) (first 1) (held 1)) v ∧
    Comes header.outside (calls base (first 1) own) own (machine 1) (first 1) renew.entry .call (base + BitVec.ofNat 64 0x45c) (renew.entry.start base (first 1)) [] v ∧
    Owed (machine 1) (first 1) renew.entry .call (renew.entry.start base (first 1)) 64 v ∧ (renew.contract () header.caller base own []).Owes 64 (machine 1) v := by
  have nz : size (first 1) ≠ 0#64 := by rw [size_]; decide
  obtain ⟨v, e, comes, owed⟩ := arrive a (safe 1) (det 1) (entered 1) nf (.stored (.reg 1) 8) (available 1 renew (List.mem_cons_of_mem _ List.mem_cons_self) nofun (a.hasRenew base)).1 (at_renew base)
    (wayRenew a (loaded_ 1) (safe 1) (det 1) nz (by rw [old_]; decide)) (siteRenew (base := base) a (loaded_ 1)) (laterRenew own _ _ _)
  have n : (arg 64 v 2).toNat ≠ 0 := by rw [(cameRenew e).2.2]; exact pos nz
  refine ⟨v, e, comes, owed, ⟨n, trivial⟩, n, ?_⟩
  change arg 64 v 1 = 0 ∨ own.Ours [] (arg 64 v 1)
  rw [(cameRenew e).2.1]; exact a.ours
theorem comesGive (a : Facts (machine 2) (first 2) own (held 2)) (nf : NoFar (accessPlan base) (calls base (first 2) own)) : ∃ v,
    Through.Came (machine 2) (release.entry.start base (first 2)) (site (image base) 10) (first 2) (atGive (image base) (first 2) (held 2)) v ∧
    Comes header.outside (calls base (first 2) own) own (machine 2) (first 2) release.entry .call (base + BitVec.ofNat 64 0x448) (release.entry.start base (first 2)) [] v ∧
    Owed (machine 2) (first 2) release.entry .call (release.entry.start base (first 2)) 64 v ∧ (release.contract user header.caller base own []).Owes 64 (machine 2) v := by
  obtain ⟨v, e, comes, owed⟩ := arrive a (safe 2) (det 2) (entered 2) nf (.stored (.reg 1) 16) (available 2 release (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) nofun (a.hasGive base)).1 (at_give base)
    (wayGive a (loaded_ 2) (safe 2) (det 2) (by rw [size_]; decide) (by rw [old_]; decide)) (siteGive (base := base) a (loaded_ 2)) (laterGive own _ _ _)
  exact ⟨v, e, comes, owed, owesGive a e⟩
theorem usedAlloc (f : Fits 0 own) : Used 0 own alloc () :=
  have ⟨v, _, comes, owed, due⟩ := comesAlloc f.facts f.nf
  ⟨.call, 0x484, List.mem_singleton_self _, [], v, comes, owed, due, nofun⟩
theorem usedRenew (f : Fits 1 own) : Used 1 own renew () :=
  have ⟨v, _, comes, owed, due⟩ := comesRenew f.facts f.nf
  ⟨.call, 0x45c, List.mem_singleton_self _, [], v, comes, owed, due, nofun⟩
theorem usedGive (f : Fits 2 own) : Used 2 own release user := by
  obtain ⟨v, e, comes, owed, due⟩ := comesGive f.facts f.nf
  refine ⟨.call, 0x448, List.mem_singleton_self _, [], v, comes, owed, due, fun r hr => ?_⟩
  cases hr
  rw [(cameGive e).2, old_]; decide

/-! ## One call for each premise -/
theorem small_ : ∀ c : Fin 3, header.Small base (first c) 96 (held c) (header.handed (block (held c))) := by unfold Header.Small; decide +kernel
theorem ends_ (c : Fin 3) : ∃ replies e, (header.listed = [] → replies = []) ∧ exactly value (header.seen (first c) replies) (held c) e ∧ e.Is none := by
  refine ⟨[⟨0, 0, 0, 0, none, .none, []⟩], _, nofun, rfl, ?_⟩
  by_cases z : c = 2
  · subst c
    rw [valGone (x := header.seen (first 2) [⟨0, 0, 0, 0, none, .none, []⟩]) rfl ((size_ 2).trans (by decide)) (by rw [old_]; decide)]
    trivial
  · rw [valFail (x := header.seen (first c) [⟨0, 0, 0, 0, none, .none, []⟩]) rfl (by change size (first c) ≠ 0#64; rw [size_, asked, ite_eq_right z]; decide) rfl]
    trivial
theorem callIf {full : Bool} {used_ : Option Nat} (c : Fin 3) (whole_ : full = true → c ≠ 0) (which : used_ = none ∨ used_ = some c.val) {permits : header.Seen → header.Held → Prop} (ok : permits (header.seen (first c)) (held c)) :
    Joint.Example header .anywhere full used_ none models permits (fun _ _ => 96) 96 (exactly value) handed := by
  obtain ⟨own, f⟩ := fits c
  rw [handed_same]
  refine ⟨base, accessPlan base, machine c, first c, own, (), held c, ⟨by decide, by decide⟩, loaded_ c, safe c, det c, entered c, by change home.toNat < 2^55; decide, link c,
    ends_ c, nofun, nofun, nofun, ⟨fun _ => f.ag, fun _ => f.ar, fun _ => f.ap, trivial⟩, ?_, three nofun nofun nofun,
    ⟨nofun, nofun, trivial, trivial, fun w mem => .inl (by rw [List.mem_singleton.mp mem]),
      ⟨holder_given c, pool_given c, trivial⟩, ⟨text_given c, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩,
    ok, (room_ c).aligned, fun _ => room_ c, rfl, apart_ c, fun _ => small_ c, nofun, ?_,
    fun _ => ⟨nofun, f.starts⟩, fun _ => ⟨f.away, fun i hi => ?_⟩, fun _ => ⟨f.heap, only⟩,
    fun yes => ⟨?_, ordinary c (whole_ yes), trivial, trivial, nofun⟩, nofun, distinct c⟩
  · intro k e
    rcases which with rfl | rfl
    · cases e
    · cases e
      match c, f with
      | 0, f => exact usedAlloc f
      | 1, f => exact usedRenew f
      | 2, f => exact usedGive f
  · change ApartAll (oneRoot header.blocks header.arrays)
      [⟨true, below (first c) 96, 96⟩, ⟨true, holder.base (first c), 16⟩, ⟨true, pool.base (first c), 24⟩, ⟨true, text.place.address (first c), 1 * (bytes_ (held c)).length⟩]
    rw [below_, holder_base, pool_base, text_at, length_]
    by_cases z : c = 0
    · subst c
      exact apart_empty (all := [⟨true, 0x100000060#64, 96⟩, ⟨true, BitVec.ofNat 64 0x100000000, 16⟩, ⟨true, BitVec.ofNat 64 0x100000010, 24⟩]) (apart_below (by decide +kernel)) true _
    · rw [show before c = 0x100000030#64 from ite_eq_right z, show many c = 16 from ite_eq_right z]
      exact apart_below (by decide +kernel)
  · rw [f.bytes_, f.errno]
    exact ⟨i, by omega, rfl⟩
  · change ∀ a ∈ [(⟨true, holder.base (first c), 16⟩ : Memory.Area), ⟨false, pool.base (first c), 24⟩, ⟨false, text.place.address (first c), 1 * (bytes_ (held c)).length⟩], 0 < a.size
    rw [length_, show many c = 16 from ite_eq_right (whole_ yes)]
    simp
theorem call {full : Bool} {used_ : Option Nat} (c : Fin 3) (whole_ : full = true → c ≠ 0) (which : used_ = none ∨ used_ = some c.val) :
    Joint.Example header .anywhere full used_ none models allowed (fun _ _ => 96) 96 (exactly value) handed := callIf c whole_ which (allowed_ c)
/-- In the second call the caller really hands over a block: the old text. -/
theorem hands_0 : ∃ _ : Unit, ExampleShows header .anywhere models allowed (fun _ _ => 96) 96 (exactly value) handed (.computed { pointer := .stored (.reg 0) 0, size := { each := some (1, .field ⟨.reg 0, 8, 8⟩) } }) := by
  refine ⟨(), callIf 1 (fun _ => by decide) (.inl rfl) ⟨allowed_ 1, fun none_ => ?_⟩⟩
  have b := (handed_eq (header.seen (first 1)) (held 1)).trans (oneBlock (c := 1) (by decide))
  have e : handed (header.seen (first 1)) (held 1) = [] := congrArg (· ++ []) none_
  rw [e] at b
  cases b
theorem possible : (Says.described takesOne).Possible 64 header.library user := by
  obtain ⟨own, f⟩ := fits 2
  obtain ⟨_, _, _, h, v, _, _, o, _⟩ := usedGive f
  exact ⟨base, own, h, machine 2, v, ⟨by decide, by decide⟩, o.1⟩
theorem places (base : BitVec 64) : MemoryOutside header base ∧ AssumedOutside header base ∧ PlacesInside header base := by
  refine ⟨⟨nofun, nofun⟩, three nofun nofun nofun, three ?_ ?_ ?_⟩ <;> intro d place <;> cases List.mem_singleton.mp place
  · exact ⟨code base, List.mem_cons_self, 25, (by show 26 < 30; decide), (at_alloc base).symm⟩
  · exact ⟨code base, List.mem_cons_self, 15, (by show 16 < 30; decide), (at_renew base).symm⟩
  · exact ⟨code base, List.mem_cons_self, 10, (by show 11 < 30; decide), (at_give base).symm⟩

end OpenDoor.resize.Example
namespace OpenDoor.resize
open Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Steps.resize (site)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
/-- 96 bytes: 32 for `resize`, and 64 for the program's allocator (our own number). -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [] allowed (fun _ _ => 96) 96 none (fun _ => exactly value) handed where
  sound := header_sound
  settled := nofun
  fair _ := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨fair, possible⟩, trivial⟩
  outside := fun base _ _ => places base
  aligned := fun base _ _ => (by decide +kernel : (((List.range 30).all fun i => width i == Claim.align (listing.op i)) && true) = true)
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), call 1 (fun _ => by decide) (.inl rfl)⟩
  leaves i := i.elim0
  pointers := by
    intro k a some_ _
    match k, some_ with
    | 0, _ => exact ⟨(), none, call 0 nofun (.inr rfl)⟩
    | 1, _ => exact ⟨(), none, call 1 nofun (.inr rfl)⟩
    | 2, _ => exact ⟨(), none, call 2 nofun (.inr rfl)⟩
  works := fun _ base _ low => works base low

end OpenDoor.resize
namespace OpenDoor.resize.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Steps.resize (site)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
variable {c : Fin 3} {own : Own}

theorem runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [] allowed (fun _ _ => 96) 96 none (fun _ => exactly value) handed := result

/-! ## The answers -/
theorem ready (f : Fits c own) : header.Ready allowed (fun _ _ => 96) (header.handed (handed (header.seen (first c)) (held c))) base (accessPlan base) (machine c) (first c) own () (held c) := by
  refine ⟨⟨by decide, by decide⟩, loaded_ c, safe c, det c, entered c, by change home.toNat < 2^55; decide, link c, nofun, nofun, nofun,
    fun a mem nz => available c a mem (three (P := fun a => a.outside ≠ .quiet) nofun nofun nofun a mem) nz, three nofun nofun nofun,
    ⟨nofun, nofun, trivial, trivial, fun w mem => .inl (by rw [List.mem_singleton.mp mem]),
      ⟨holder_given c, pool_given c, trivial⟩, ⟨text_given c, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩,
    allowed_ c, (room_ c).aligned, fun _ => room_ c, apart_ c, by rw [handed_eq]; exact f.starts, by rw [handed_eq]; exact f.away, ?_, by rw [handed_eq]; exact f.heap,
    only, nofun, distinct c⟩
  intro i hi
  rw [f.bytes_, f.errno]
  exact ⟨i, by omega, rfl⟩
/-- One byte fits at 0x100000050, in the allocator's own memory, also when it is called. -/
theorem Fits.space (f : Fits c own) {target pc : BitVec 64} {out : StateSnap} {v : State} (e : Through.Came (machine c) target pc (first c) out v)
    (same : ∀ q, ¬ Library.Stack 96 (first c) q → out.V q = memory (first c) q) : Fitting (machine c) (own.bytes []) own.errno v 0x100000050#64 1 (.every 1) := by
  have lib : ∀ q, bytes 0x100000050#64 1 q → own.bytes [] q := by
    rintro q ⟨i, hi, rfl⟩
    cases Nat.lt_one_iff.mp hi
    exact (f.bytes_ _).mpr ⟨16, by decide, by decide⟩
  have use : Usable (first c) 0x100000050#64 1 := ⟨readable c (a := 0x100000050) (n := 1) (by decide) (by decide), ((budget c).slice 5 1 (by decide)).byte⟩
  refine ⟨by decide, by decide, Nat.mod_one _, lib, ?_, Walks.usable e.walk use ?_, fun q h => f.heap.reach q (f.starts.within _ (lib q h))⟩
  · rw [f.errno]
    intro q h b
    have := lies (a := 0x100000050) (n := 1) (by decide) h
    have := lies (a := 0x100000040) (n := 4) (by decide) b
    omega
  · intro i hi
    have w := f.starts.within _ (lib _ ⟨i, hi, rfl⟩)
    rw [(e.mem _ (heap_low use.read.low hi)).trans (same _ fun stk => f.facts.clear _ stk w)]
    exact use.read.present i hi

/-- A first text of one byte: `resize` calls `alloc`, and a block of one byte fits. -/
theorem gives_at_0 : ∃ _ : Unit, header.ExampleGives 0 models allowed (fun _ _ => 96) handed := by
  refine ⟨(), ?_⟩
  obtain ⟨own, f⟩ := fits 0
  let calm := own.calm own.comes
  have t := f.heap.tidy
  have heapCalm : HeapGiven calm (machine 0) (block (held 0)) := ⟨⟨t.pos, t.one, t.out, t.apart⟩, f.heap.given, f.heap.once, f.heap.reach⟩
  have a : Facts (machine 0) (first 0) calm (held 0) :=
    ⟨f.facts.box, f.facts.ptr, f.facts.txt, f.facts.stack, f.facts.starts, heapCalm, f.facts.away, f.facts.apart, f.facts.zero, f.facts.there⟩
  have nf : NoFar (accessPlan base) (calls base (first 0) calm) := by
    have nf0 := f.nf
    intro g mem x
    rcases List.mem_cons.mp mem with rfl | mem
    · exact nf0 _ List.mem_cons_self x
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact nf0 _ (List.mem_cons_of_mem _ List.mem_cons_self) x
      · cases List.mem_singleton.mp mem
        exact nf0 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) x
  obtain ⟨v, e, comes, owed, due⟩ := comesAlloc a nf
  have n : (Size.reg 1).of v = 1 := by change (arg 64 v 1).toNat = 1; rw [(cameAlloc e).2, size_]; decide
  exact ⟨base, accessPlan base, machine 0, first 0, own, (), held 0, ready f, alloc, (), .call, [], v, .reg 1, .every 1, 0x100000050#64,
    ⟨.here, a.hasAlloc base, ⟨0x484, List.mem_singleton_self _, comes⟩, owed, due⟩, (fun _ h => nomatch h), rfl,
    by rw [n]; exact f.space e fun q no => entry_same (image base) (first 0) (held 0) q no⟩
/-- A text of 16 bytes becomes one of one byte: `resize` calls `renew` with the old block, which is not NULL, and a block of one byte fits. -/
theorem moves_at_1 : ∃ _ : Unit, header.ExampleMoves 1 models allowed (fun _ _ => 96) handed := by
  refine ⟨(), ?_⟩
  obtain ⟨own, f⟩ := fits 1
  obtain ⟨v, e, comes, owed, due⟩ := comesRenew f.facts f.nf
  have n : (Size.reg 2).of v = 1 := by change (arg 64 v 2).toNat = 1; rw [(cameRenew e).2.2, size_]; decide
  have fit := f.space e fun q no => entry_same (image base) (first 1) (held 1) q no
  exact ⟨base, accessPlan base, machine 1, first 1, own, (), held 1, ready f, renew, (), .call, [], v, 1, .reg 2, .every 1, 0x100000050#64,
    ⟨.there .here, f.facts.hasRenew base, ⟨0x45c, List.mem_singleton_self _, comes⟩, owed, due⟩, trivial, rfl, by rw [(cameRenew e).2.1, old_]; decide,
    by rw [n]; exact ⟨fit.some, fit.low, fit.aligned, fun q h => .inl (fit.outOf q h), fit.notErrno, fit.usable, fit.reach⟩⟩
end OpenDoor.resize.Example
end
