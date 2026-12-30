/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHanded
import CertiFFI.Card.Entry.CallSafety.JointHeapJump
import CertiFFI.Card.Entry.CallSafety.KnownCall
import CertiFFI.Card.Entry.CallSafety.MemorySignedAnywhere
import CertiFFI.Card.Tests.JointClaim.Drop.Code
import CertiFFI.Card.Tests.JointClaim.Drop.Paths
/-! `drop(b, release)` gives the block `b->data` back: it calls `release(b->data)` as its last act, by a jump. `release` is any function that takes back a block, and it may make system calls. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Tests.Drop
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats Way Home)
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000

/-! ## The statement -/
/-- `struct box { int tag; void *data; }`, of which only `data` is read. -/
def box : Memory.Block := ⟨.reg 0, 16, 8, [⟨8, 8, 1, []⟩], .read, false, false⟩
/-- `void release(void *)`: it may change the allocator's memory, and returns nothing. -/
def takesOne : Described := { library := true, inputs := [⟨0, 0, 64, []⟩], answer := .void, allowed := fun _ _ => True }
def release : Assumption := { entry := .behind (.reg 1), room := 64, calls := [], jumps := [0x568], outside := .system (.takes 0), says := .described takesOne }
abbrev header : Header := { code, reaches := fun _ => [], blocks := [box], assumed := [release], listed := [0], free18 := true, kept := 18, answer := .void }
def data (m : header.Held) : BitVec 64 := (show Vector (BitVec 64) 1 from (show Contents box.parts from m.blocks.1).1)[0]
abbrev user : takesOne.Model := fun _ _ out => out.fresh = []
abbrev models : Models header.assumed := (user, ())
/-- The block to which `b->data` points, if it is not NULL. The function touches no byte of it. -/
abbrev handed : header.Seen → header.Held → List (BitVec 64 × Nat) := handedAt header [(.stored (.reg 0) 8, 0)]
abbrev block (m : header.Held) : List (BitVec 64 × Nat) := if data m = 0#64 then [] else [(data m, 0)]
def over (gone : List (BitVec 64)) : End header := .returns ⟨(), (), ⟨((), ()), (), (), (), (), ()⟩, []⟩ [] gone
/-- Exactly one call, `release(b->data)`; then the end, and the block is gone. -/
def value (c : header.Seen) (m : header.Held) : End header :=
  match c.replies with
  | [] => .asks ⟨0, Nat.zero_lt_one⟩ ([(data m).toNat], (), ⟨(), (), (), (), (), (), ()⟩)
  | _ => over (if data m = 0#64 then [] else [data m])
/-- `release` is not NULL. -/
abbrev allowed (c : header.Seen) (_ : header.Held) : Prop := c.x 1 ≠ 0#64

/-! ## Registers -/
export Steps.drop (path0.after0 path0.out path0.body site)
theorem out_g (img : _) (t : StateSnap) (d : BitVec 64) : (path0.out img t d).g = (t.g.setIfInBounds 0 d).setIfInBounds 16 t.g[1] := by
  have e0 : (path0.after0 img t d).g = t.g.setIfInBounds 0 d := congrArg (t.g.setIfInBounds 0 ·) (Transfer.loadX d)
  have e : (path0.out img t d).g = (path0.after0 img t d).g.setIfInBounds 16 (path0.after0 img t d).g[1] := congrArg ((path0.after0 img t d).g.setIfInBounds 16 ·) (Transfer.copyX _ 1 16 (by decide))
  rw [e]; simp only [e0]; congr 1; simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
theorem word (g : Vector (BitVec 64) 31) (r : Nat) (h : r < 31) : ((Claim.reg 64 g r).extractLsb' 0 64) = g[r] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Claim.reg, h, hi]
theorem arg_of (v : State) (r : Nat) (h : r < 31) : arg 64 v r = v.regs.gpr[r] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [arg, Claim.reg, h, hi]

variable {plan : AccessPlan} {E : Env} {s : State} {base : BitVec 64} {own : Own} {m : header.Held} {all : List Memory.Area}

/-! ## The block and the heap -/
theorem handed_eq (x : header.Seen) (m : header.Held) : handed x m = block m := by
  show blockAt 0 (some ((data m).setWidth 64)) ++ [] = _
  rw [List.append_nil, BitVec.setWidth_eq]; rfl
theorem no_bytes (p q : BitVec 64) : ¬ bytes p 0 q := by unfold bytes; omega
theorem block_empty (m : header.Held) (q : BitVec 64) : ¬ InBlocks (block m) q := by
  rintro ⟨b, mem, inside⟩
  dsimp only [block] at mem; split at mem
  · cases mem
  · cases List.mem_singleton.mp mem; exact no_bytes _ _ inside
theorem scope_same (all : List Memory.Area) (m : header.Held) : header.scope all (block m) [] = Memory.InAreas all := by
  have mine : header.mine (block m) [] = block m := by
    show [] ++ (block m).filter (fun b => !([] : List (BitVec 64)).contains b.1) = block m
    rw [List.nil_append]; exact List.filter_eq_self.mpr fun _ _ => rfl
  funext q
  show ((Memory.InAreas all q ∧ ¬ InBlocks (block m) q) ∨ InBlocks (header.mine (block m) []) q) = _
  rw [mine]
  exact propext ⟨fun x => x.elim (·.1) fun no => absurd no (block_empty m q), fun x => .inl ⟨x, block_empty m q⟩⟩
/-- What the proof uses of one call. `all`: the described areas. -/
structure Known (E : Env) (s : State) (own : Own) (m : header.Held) (all : List Memory.Area) : Prop where
  box : Memory.BlockGiven box E s m.blocks.1
  stack : StackGiven 64 E s
  starts : own.Starts (block m)
  heap : HeapGiven own E (block m)
  away : ∀ q, bytes (below s 64) 64 q → ¬ own.whole q
  a0 : all[0]? = some ⟨true, below s 64, 64⟩
  a1 : all[1]? = some ⟨false, Drop.box.base s, 16⟩
theorem whole_of_block (st : own.Starts (block m)) (ne : data m ≠ 0#64) {q : BitVec 64} (b : own.Block [] (data m) q) : own.whole q := by
  rw [show block m = [(data m, 0)] from ite_eq_right ne] at st
  exact (st q).mpr (.inr ⟨_, List.mem_singleton_self _, b⟩)

/-! ## The end -/
def Done (E : Env) (s : State) (base : BitVec 64) (own : Own) (m : header.Held) (all : List Memory.Area) (h : History) (t : State) : Prop :=
  (true = true → header.Follows base own E (exactly value) s m h) ∧ ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives base E s t e) ∧ header.Holds base s own m 64 all (block m) h t e
theorem ended {h : History} {t : State} {g : Vector (BitVec 64) 31} {V : Bytes} {gone : List (BitVec 64)} (follows : header.Follows base own E (exactly value) s m h) (r : value (header.seen s (header.replies own h)) m = over gone)
    (news : header.news h = []) (still : header.still (block m) h = []) (went : gone = (header.gone (block m) h).map (·.1))
    (pc : t.regs._PC = E.ret) (low : LowFloats s t) (st : atEnd header.outside own.leaves s g s.regs.SP_EL0 none V t) (kept : ∀ j (h : j < 31), 18 ≤ j → j ≠ 30 → j ≠ 18 → g[j] = s.regs.gpr[j])
    (others : ∀ q, (memory s q).isSome = true → (∀ a ∈ all, a.written = true → ¬ bytes a.start a.size q) → ¬ own.whole q → V q = memory s q) : Done E s base own m all h t := by
  refine ⟨fun _ => follows, over gone, r.symm, fun _ => ⟨pc, low⟩, ?_⟩
  have left : ∀ bs, (⟨((), ()), (), (), (), (), ()⟩ : header.Left).HoldsBut base own.errno s V m bs := by
    intro bs
    have l : (⟨((), ()), (), (), (), (), ()⟩ : header.Left).Holds base own.errno s V m := ⟨⟨.inl rfl, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
    cases bs with
    | nil => exact l
    | cons _ _ => exact ⟨V, fun _ _ => rfl, l⟩
  refine ⟨g, V, ⟨by rw [news]; exact .refl _, by rw [went], fun _ no => nomatch no⟩, by rw [still]; exact st, fun j h lo n e => kept j h lo n (e rfl), (by first | exact trivial | exact rfl | (unfold AllPoint; simp)), trivial, (fun _ no => nomatch no), trivial, trivial, ?_, left _⟩
  rw [still]
  intro q some_ no inside
  exact others q some_ no fun w => by obtain ⟨_, no, _⟩ := inside rfl w; cases no

/-! ## What is assumed about `release` -/
abbrev contract (base : BitVec 64) (own : Own) : Library.Contract := release.contract user header.caller base own []
abbrev fars (base : BitVec 64) (own : Own) (s : State) : List Far := [release.far base own s]
def More (base : BitVec 64) (own : Own) (touch : History → BitVec 64 → Prop) (v : State) : Prop := ∀ q, (contract base own).Changes v q → own.bytes [] q ∨ own.Taken [] v release.outside q ∨ touch [] q
def Assumed (E : Env) (s : State) (base : BitVec 64) (own : Own) (touch : History → BitVec 64 → Prop) : Prop := arg 64 s 1 ≠ 0#64 → (∃ i, E.code (arg 64 s 1) i) ∧ Through.Apart (arg 64 s 1) [code base] ∧
  ∀ v, Comes (.system .none) (fars base own s) own E s (.behind (.reg 1)) .last (base + BitVec.ofNat 64 0x568) (arg 64 s 1) [] v → Owed E s (.behind (.reg 1)) .last (arg 64 s 1) 64 v → (contract base own).Owes 64 E v → More base own touch v →
    Behaves (.system (.takes 0)) false .last (contract base own) E 64 v own [] ∧ ∀ t r, Returns (.system (.takes 0)) E v t r own [] → own.GoesOn [] ⟨0, v, t, r⟩ (.system (.takes 0))
theorem finds (base : BitVec 64) (own : Own) (h : History) (E : Env) (v : State) : takesOne.Finds base own h E v ⟨(), (), (), (), (), (), ()⟩ := ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
/-- What `release` asks can be paid with our stack pointer and `b->data` in x0. -/
theorem owes (known : Known E s own m all) {v : State} (sp : v.regs.SP_EL0 = s.regs.SP_EL0) (x0 : arg 64 v 0 = data m) : (contract base own).Owes 64 E v := by
  refine ⟨⟨fun w mem => .inl (by rw [List.mem_singleton.mp mem]), nofun, _, finds base own [] E v, ?_, ?_⟩, ?_⟩
  · intro i j hi hj lt
    have : j < 1 := hj
    omega
  · intro _ a mem q inside mine
    cases (List.mem_singleton.mp mem : a = _)
    refine known.away q ?_ (known.starts.within q mine)
    have e : below v 64 = below s 64 := by unfold below; rw [sp]
    rw [← e]; exact inside
  · show arg 64 v 0 = 0 ∨ own.Ours [] (arg 64 v 0)
    rw [x0]
    by_cases z : data m = 0#64
    · exact .inl z
    · obtain ⟨_, n, _, _, given⟩ := known.heap.given (data m, 0) (by show _ ∈ (if data m = 0#64 then [] else [(data m, 0)]); rw [ite_eq_right z]; exact List.mem_singleton_self _)
      exact .inr ⟨n, given, fun q inside => whole_of_block known.starts z ⟨n, given, inside⟩⟩

/-! ## The way -/
def start (s : State) : StateSnap := ⟨s.regs.gpr, s.regs.SP_EL0, none, memory s⟩
theorem at_br (base : BitVec 64) : site (CertiFFI.Card.Tests.Drop.image base) 2 = base + BitVec.ofNat 64 0x568 := by
  show Layout.pc (base + 0x560#64) _ 2 = _
  rw [SignedCall.pc_shift]; rfl
structure AtBr (s : State) (m : header.Held) (out : StateSnap) : Prop where
  x0 : out.g[0] = data m
  x16 : out.g[16] = arg 64 s 1
  high : ∀ j (h : j < 31), 18 ≤ j → out.g[j] = s.regs.gpr[j]
  sp : out.sp = s.regs.SP_EL0
  V : out.V = memory s
/-- Our two steps up to the jump. -/
theorem path (placed : Layout.Placed plan E (code base).pc (code base).text (code base).width) (good : E.Safe) (det : CodeDet E.code) (known : Known E s own m all) :
    ∃ out n, AtBr s m out ∧ E.code (base + BitVec.ofNat 64 0x568) (Branch.BR.encode ⟨16#5⟩) ∧
      RecordedContractN plan E (Memory.InAreas all) n (site (CertiFFI.Card.Tests.Drop.image base) 0) (base + BitVec.ofNat 64 0x568) (atSnap s (start s)) (atSnap s out) := by
  have x0 : (start s).g[0] = Drop.box.base s := (arg_of s 0 (by decide)).symm
  have span : SpanAt (Memory.InAreas all) (Drop.box.base s + BitVec.ofNat 64 8) 8 8 := known.box.span (List.mem_of_getElem? known.a1) (by decide) (by decide) (by decide)
  have perm : ReadOK s (memory s) (Drop.box.base s + BitVec.ofNat 64 8) 8 (data m) := known.box.loadNow (.inl rfl) (by decide) ((known.box.holds (.inl rfl)).1 0 (by decide))
  have place : baseOf (start s).g (start s).sp 0 + BitVec.ofInt 64 8 = Drop.box.base s + BitVec.ofNat 64 8 := congrArg (· + BitVec.ofInt 64 8) x0
  have g := out_g (CertiFFI.Card.Tests.Drop.image base) (start s) (data m)
  have word := placed.code 2 (show 2 < 3 by decide)
  have here : Layout.pc (code base).pc (code base).text 2 = base + BitVec.ofNat 64 0x568 := at_br base
  rw [here] at word
  refine ⟨path0.out (CertiFFI.Card.Tests.Drop.image base) (start s) (data m), 2, ⟨?_, ?_, fun j h lo => ?_, rfl, rfl⟩, word, ?_⟩
  · simp (disch := decide) only [g, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · simp (disch := decide) only [g, Vector.getElem_setIfInBounds_self]; exact (arg_of s 1 (by decide)).symm
  · simp (disch := omega) only [g, Vector.getElem_setIfInBounds_ne]; rfl
  · rw [← at_br]
    exact path0.body (img := CertiFFI.Card.Tests.Drop.image base) placed good det s _ (start s) (data m) (by rw [place]; exact span) (by rw [place]; exact perm)
theorem to_br (placed : Layout.Placed plan E (code base).pc (code base).text (code base).width) (good : E.Safe) (det : CodeDet E.code) (known : Known E s own m all) {fs : List Far} {scope : History → BitVec 64 → Prop}
    (mine : NoFar plan fs) (sc : scope [] = Memory.InAreas all) {End_ : History → State → Prop}
    (next : ∀ out, E.code (base + BitVec.ofNat 64 0x568) (Branch.BR.encode ⟨16#5⟩) → AtBr s m out → HeapRest plan E scope fs own End_ s s [] (base + BitVec.ofNat 64 0x568) out) :
    HeapRest plan E scope fs own End_ s s [] (site (CertiFFI.Card.Tests.Drop.image base) 0) (start s) := by
  obtain ⟨out, _, a, word_, steps⟩ := path placed good det known
  exact HeapRest.steps mine sc steps (next out word_ a)
theorem last_jump {scope : History → BitVec 64 → Prop} (good : E.Safe) (det : CodeDet E.code) (link : s.regs.gpr[30] = E.ret) (known : Known E s own m all) (assumed : Assumed E s base own scope)
    (some_ : arg 64 s 1 ≠ 0#64) {out : StateSnap} (word_ : E.code (base + BitVec.ofNat 64 0x568) (Branch.BR.encode ⟨16#5⟩)) (a : AtBr s m out) :
    HeapRest plan E scope (fars base own s) own (Done E s base own m all) s s [] (base + BitVec.ofNat 64 0x568) out := by
  obtain ⟨there, _, assume⟩ := assumed some_
  have stackMem : (⟨true, below s 64, 64⟩ : Memory.Area) ∈ all := List.mem_of_getElem? known.a0
  have x0 : ∀ v, First s out v → arg 64 v 0 = data m := fun v first => by rw [arg_of v 0 (by decide), Vector.ext_iff.mp first.regs 0 (by decide)]; exact a.x0
  have st := known.starts
  have clear : ∀ q, Library.Lent 64 out q → ¬ own.whole q := by
    intro q inside
    refine known.away q ?_
    unfold Library.Lent at inside
    rw [a.sp] at inside
    exact inside
  refine HeapRest.jump (k := 0) (rn := 16#5) (c := contract base own) (signs := false) good det
    ⟨word_, there, by decide, a.x16, (a.high 30 (by decide) (by decide)).trans link, a.sp, by rw [a.sp]; exact known.stack.bytes, by rw [a.sp]; exact known.stack.aligned⟩ rfl rfl rfl rfl (List.mem_singleton_self _) clear (fun _ => known.heap.tidy) st.within assume ?_ ?_
  · intro v first
    have due := owes (base := base) known (first.sp.trans a.sp) (x0 v first)
    refine ⟨due, due.2, ?_⟩
    rintro q ((⟨_, mine⟩ | ⟨_, _, _, b, mem, _⟩) | taken)
    · exact .inl mine
    · exact nomatch (show b ∈ ([] : List Memory.Area) from mem)
    · exact .inr (.inl taken)
  · intro v t r first _ _ back pc top low stays
    classical
    have due := owes (base := base) known (first.sp.trans a.sp) (x0 v first)
    have took : header.took [⟨0, v, t, r⟩] = if data m = 0#64 then [] else [data m] := by
      show (if arg 64 v 0 = 0 then [] else [arg 64 v 0]) ++ [] = _
      rw [x0 v first, List.append_nil]; rfl
    let W : Bytes := fun q => if Untagged q then memory t q else memory s q
    refine ended (g := t.regs.gpr) (V := W) (gone := if data m = 0#64 then [] else [data m]) ?_ (by simp [value, Header.seen, Joint.seen, Header.replies, repliesOf]) ?_ ?_ ?_ pc low
      ⟨stays, rfl, top, trivial, fun q u => (ite_eq_left u).symm⟩ ?_ ?_
    · refine ⟨trivial, fun _ => ⟨⟨0, Nat.zero_lt_one⟩, _, rfl, rfl, ?_, rfl, _, finds base own [] E v, trivial, trivial, rfl, rfl, rfl⟩⟩
      show [(data m).toNat] = [((Claim.reg 64 v.regs.gpr 0).extractLsb' 0 64).toNat]
      rw [word _ 0 (by decide), first.regs, a.x0]
    · rfl
    · unfold Header.still; rw [took]; dsimp only [block]; split <;> simp
    · unfold Header.gone; rw [took]; dsimp only [block]; split <;> simp
    · intro j hj lo n30 n18
      exact (back.saved j hj (by omega) n30).trans (a.high j hj lo)
    · intro q there no notOwn
      by_cases u : Untagged q
      · have same : out.V q = memory s q := congrFun a.V q
        refine (ite_eq_left u).trans ((back.same q u (by rw [same]; exact there) ?_ ?_).trans same)
        · rintro ((⟨_, mine⟩ | ⟨_, _, _, b, mem, _⟩) | taken)
          · exact notOwn (st.within q mine)
          · exact nomatch (show b ∈ ([] : List Memory.Area) from mem)
          · exact notOwn (taken_whole due.2 (fun _ => known.heap.tidy) taken)
        · intro inside
          refine no _ stackMem rfl ?_
          unfold Library.Lent at inside
          rw [a.sp] at inside
          exact inside
      · exact ite_eq_right u

theorem first_ (base : BitVec 64) (low : base.toNat < 2^54) : (Layout.pc (code base).pc (code base).text 0).toNat = base.toNat + 0x560 := by
  show (Layout.pc (base + 0x560#64) listing 0).toNat = _
  rw [SignedCall.pc_shift, show Layout.pc 0x560#64 listing 0 = 0x560#64 from by decide +kernel, BitVec.toNat_add]
  show (base.toNat + 0x560) % 2^64 = _; omega
theorem works_block (base : BitVec 64) (lowBase : base.toNat < 2^54) : WorksJoint header models base allowed (fun _ _ => 64) none (exactly value) (fun _ m => block m) := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det here own h m hs prem
  obtain ⟨_, each, _, given, allowed_, lent, _, lasting, away, heap, _⟩ := prem
  obtain ⟨_, _, _, _, _, blocks, _⟩ := given
  have starts := (lasting rfl).2
  have away := away rfl
  obtain ⟨heap, only⟩ := heap rfl
  have stackAway : ∀ q, bytes (below s 64) 64 q → ¬ own.whole q := by
    change AwayOr own 64 s (block m) _ at away
    cases l : block m with
    | nil => rw [l] at away; exact fun q inside => away _ List.mem_cons_self q inside
    | cons _ _ => rw [l] at away; exact fun q inside => away.1 _ (List.mem_singleton_self _) q inside
  have known : Known E s own m (header.allAreas base s h 64 m ++ header.errnoArea own) := ⟨blocks.1, lent (by show 64 ≠ 0; decide), starts, heap, stackAway, rfl, rfl⟩
  have assumed : Assumed E s base own (header.scope (header.allAreas base s h 64 m ++ header.errnoArea own) (block m)) := fun ne =>
    ⟨(each.1 ne).1, (each.1 ne).2.1 rfl, fun v comes owed owes more =>
      let b := (each.1 ne).2.2 .last 0x568 (List.mem_singleton_self _) [] v comes owed owes fun _ => more
      ⟨b.1, fun t r ret => (b.2 t r ret).1⟩⟩
  have mine : NoFar plan (fars base own s) := by
    refine .of only (fun f mem => ?_) fun f mem => ?_
    · rw [List.mem_singleton.mp mem, first_ base lowBase]; have c : (code base).text.count = 3 := rfl; rw [c]; omega
    · cases List.mem_singleton.mp mem
      exact (assumed allowed_).2.1
  refine HeapRest.ends own (out := start s) here ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩ fun low link => ?_
  exact to_br loaded good det known mine (scope_same _ _) fun out word_ a => last_jump good det link known assumed allowed_ word_ a
theorem handed_same : handed = fun _ m => block m := funext fun x => funext fun m => handed_eq x m
theorem works (base : BitVec 64) (lowBase : base.toNat < 2^54) : WorksJoint header models base allowed (fun _ _ => 64) none (exactly value) handed :=
  Eq.mpr (congrArg (fun f => WorksJoint header models base allowed (fun _ _ => 64) none (exactly value) f) handed_same) (works_block base lowBase)
end CertiFFI.Card.Tests.Drop
end
