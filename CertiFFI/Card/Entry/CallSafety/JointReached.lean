/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimFars
import CertiFFI.Card.Entry.CallSafety.JointClaimGives
import CertiFFI.Card.Entry.CallSafety.JointHeapRules
/-! # Our function REACHES a call: from the rules of its proof
`Header.ExampleGives` and its like ask for ONE call in which our function really comes to its call of an assumed function, with all that it owes. The proof of `works` has shown all of that on its way, for every call. This file takes it from there, so that nobody walks the way a second time.
THE IDEA. Take a library from which no call ever comes back (`Far.mute`), and an end that never holds. Then nobody can prove that our function comes to a good end (`Sure.never`). But the rules prove it as soon as the assumption about the called function holds. So it does not hold;
and as nothing comes back, that can only be because our function came to the call and had kept its side (`reached`).
HOW TO USE IT. `tree`: the lemmas of the proof from the entry to the call, one after the other, with `Done := fun _ _ => False` and `fars := (H.fars base own s).map Far.mute`; the last one is the rule of the call itself, and it gets `holds`. What stands behind the call needs no proof: hand over
`holds`, and the rule's own `rest` is asked only for returns that can't come. `own` may have FEWER bytes than the one of the example: `Comes` then says that all the others can still be used at the call, a place for the new block among them; `Comes.more` goes back.
`reached_behind` is the same for a call that lies behind others.
`reached_with` also keeps a fact about the call, for example how many bytes it asks for: `ExampleGives` needs that, for a block has to fit. There the library does come back, except from the call that is looked for.
NOT WITH THIS FILE: a call behind one that may not come back (`mayEnd`), for example a `free` behind an `xmalloc`. WHAT IT DOES NOT SAY: that a real library answers. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- The same memory of the library, from which no call comes back. -/
def Own.mute (own : Own) : Own := { own with comes := fun _ _ _ _ => False }
/-- An assumed function at the same address, called from the same places, that never comes back. Nobody gives it the word that it may stay away: so a proof that goes over it is false. -/
def Far.mute (f : Far) : Far := { f with own := f.own.mute, outside := (match f.outside with | .quiet => .system .none | .system b => .system b), mayEnd := false }

variable {vectors : Bool} {plan : AccessPlan} {env : History → Env} {E : Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {top : BitVec 64} {s u v : State} {h : History}

theorem Far.mute_silent (f : Far) {t : State} {r : Dealt} (ret : Returns f.mute.outside E v t r f.mute.own h) : False := by
  rcases f with ⟨own, outside, entry, target, places, mayEnd⟩
  cases outside <;> exact ret.2.1

/-- No way to a good end if no end is good and no call comes back. -/
theorem Sure.never (sure : Sure vectors plan env scope (fars.map Far.mute) lands top (fun _ _ => False) h s) : False := by
  have silent {k : Nat} {f : Far} {E : Env} {h : History} {v : State} (at_ : (fars.map Far.mute)[k]? = some f) : ¬ ∃ t r, Returns f.outside E v t r f.own h := by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? at_)
    rintro ⟨t, r, ret⟩
    exact g.mute_silent ret
  have stays {k : Nat} {f : Far} (at_ : (fars.map Far.mute)[k]? = some f) : f.mayEnd ≠ true := by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? at_)
    nofun
  induction sure with
  | done d => exact d
  | own _ _ ih => exact ih
  | land _ _ ih => exact ih
  | far at_ _ _ _ _ _ ret _ _ => exact silent at_ ret
  | last at_ _ _ _ _ _ ret _ => exact silent at_ ret
  | farEnd at_ ends _ _ _ _ _ _ _ => exact stays at_ ends
  | lastEnd at_ ends _ _ _ _ _ _ => exact stays at_ ends

theorem Outside.mute_allocates (f : Far) : f.mute.outside.allocates = f.outside.allocates := by
  rcases f with ⟨own, outside, entry, target, places, mayEnd⟩
  cases outside <;> rfl
theorem Inside.mute : Inside (fars.map Far.mute) = Inside fars := by
  funext x
  apply propext
  unfold Inside
  refine and_congr (Eq.to_iff (congrArg (· = true) ?_)) ⟨?_, ?_⟩
  · rw [List.any_map]
    exact congrArg (fars.any ·) (funext fun f => Outside.mute_allocates f)
  · rintro ⟨f, mf, e⟩
    obtain ⟨g, mg, rfl⟩ := List.mem_map.mp mf
    exact ⟨g, mg, e⟩
  · rintro ⟨g, mg, e⟩
    exact ⟨_, List.mem_map.mpr ⟨g, mg, rfl⟩, e⟩
/-- On the way no call has come back, and the way is one with the real library, too. -/
theorem Passed.mute (p : Passed (fars.map Far.mute) E s h u) : h = [] ∧ Passed fars E s [] u := by
  induction p with
  | start => exact ⟨rfl, .start⟩
  | on _ w ih => exact ⟨ih.1, .on ih.2 (Inside.mute (fars := fars) ▸ w)⟩
  | back _ at_ _ _ _ ret _ =>
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? at_)
    exact (g.mute_silent ret).elim

/-- From one memory of the library to another that has the same `errno` and at least the same bytes. What is not the library's is then less. -/
theorem Comes.more {H : Header} {base pc target : BitVec 64} {own own' : Own} {o : Outside} {e : Entry} {how : How}
    (c : Comes o (H.fars base own s) own E s e how pc target [] v) (errno : own'.errno = own.errno) (whole : ∀ q, own.whole q → own'.whole q) (system : o ≠ .quiet) :
    Comes o (H.fars base own' s) own' E s e how pc target [] v := by
  obtain ⟨u, passed, here, go, stays⟩ := c
  refine ⟨u, passed.other own' nofun, here, go, ?_⟩
  cases o with
  | quiet => exact absurd rfl system
  | system b =>
    have mono {q : BitVec 64} (l : own'.leaves q) : own.leaves q := by
      rcases l with l | l
      · exact .inl fun w => l (whole q w)
      · exact .inr (errno ▸ l)
    exact stays.weaken fun q l => mono l

/-- THE CALL IS REACHED. `a`: the assumption number `k`. If the rules lead from the entry to a good end as soon as the assumption about `a` holds, with a library from which nothing comes back and no end that is good, then our function comes to a call of `a`, before any other call has come back, and has kept its side.
`fs`, `touch`: any; those that the rules ask for. -/
theorem Header.reached (H : Header) {base : BitVec 64} {own : Own} {k : Nat} {a : Assumption} {x : a.says.Model} {fs : List Code} {touch : History → BitVec 64 → Prop}
    (there : a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) fs))
    (tree : a.Holds x H.caller base own.mute E s fs ((H.fars base own s).map Far.mute) touch k →
      Sure vectors plan env scope ((H.fars base own s).map Far.mute) lands top (fun _ _ => False) [] s) :
    ∃ how, ∃ d ∈ a.places how, ∃ v, Comes H.outside (H.fars base own s) own E s a.entry how (base + BitVec.ofNat 64 d) (a.entry.start base s) [] v ∧
      Owed E s a.entry how (a.entry.start base s) a.room v ∧ (a.contract x H.caller base own []).Owes a.room E v := by
  refine Classical.byContradiction fun no => (tree fun nz => ⟨(there nz).1, (there nz).2, fun how d md h v came owed owes _ => ?_⟩).never
  obtain ⟨u, passed, here, go, stays⟩ := came
  obtain ⟨rfl, way⟩ := passed.mute
  exact (no ⟨how, d, md, v, ⟨u, way, here, go, stays⟩, owed, owes⟩).elim
/-- The mute far function of an assumption with system calls that comes back is the one of a memory from which nothing comes back: this is the `hit` that the rules ask for. -/
theorem Assumption.far_mute {base : BitVec 64} {own : Own} {a : Assumption} {b : Blocks} (sys : a.outside = .system b) (back : a.says.mayEnd = false) : (a.far base own s).mute = a.far base own.mute s := by
  simp only [Assumption.far, Far.mute, sys, back]

/-! ## A call that lies behind other calls -/
/-- No end is good, and every assumed function comes back: then there is no way to a good end, whatever the library. -/
theorem Sure.nowhere (all : ∀ (k : Nat) (f : Far) (how : How) (pc : BitVec 64), fars[k]? = some f → pc ∈ f.places how → f.mayEnd = false) (sure : Sure vectors plan env scope fars lands top (fun _ _ => False) h s) : False := by
  have stays {k : Nat} {f : Far} {how : How} {pc : BitVec 64} (at_ : fars[k]? = some f) (place : pc ∈ f.places how) : f.mayEnd ≠ true := by rw [all k f how pc at_ place]; nofun
  induction sure with
  | done d => exact d
  | own _ _ ih => exact ih
  | land _ _ ih => exact ih
  | far _ _ _ _ _ _ ret _ ih => obtain ⟨t, r, ret⟩ := ret; exact ih t r ret
  | last _ _ _ _ _ _ ret d => obtain ⟨t, r, ret⟩ := ret; exact d t r ret
  | farEnd at_ ends _ place _ _ _ _ _ => exact stays at_ place ends
  | lastEnd at_ ends place _ _ _ _ _ => exact stays at_ place ends
/-- Of the returns of the library only those that `P` names. -/
def Own.only (own : Own) (P : History → State → State → Dealt → Prop) : Own := { own with comes := fun h v t r => own.comes h v t r ∧ P h v t r }
theorem Returns.of_only {P : History → State → State → Dealt → Prop} {o : Outside} {own : Own} {t : State} {r : Dealt} (ret : Returns o E v t r (own.only P) h) : Returns o E v t r own h := by
  cases o with
  | quiet => exact ret
  | system b => exact ⟨ret.1, ret.2.1.1, ret.2.2⟩
/-- What is called and comes back is an assumed function, never an exit. -/
theorem Header.called_back (H : Header) {base : BitVec 64} {own : Own} (back : ∀ b ∈ H.assumed, b.says.mayEnd = false) :
    ∀ (k : Nat) (f : Far) (how : How) (pc : BitVec 64), (H.fars base own s)[k]? = some f → pc ∈ f.places how → f.mayEnd = false := by
  intro k f how pc hit place
  obtain ⟨b, hb, rfl⟩ := H.fars_called hit place
  exact back b (List.mem_of_getElem? hb)
/-- THE CALL IS REACHED, also behind other calls. As `Header.reached`, with a library that does come back: `h` are the calls before it. The assumptions about the OTHER functions are for whoever gives the tree; `Assumption.Holds.only` keeps them when returns are left out. -/
theorem Header.reached_behind (H : Header) {base : BitVec 64} {own : Own} {k : Nat} {a : Assumption} {x : a.says.Model} {fs : List Code} {touch : History → BitVec 64 → Prop}
    (back : ∀ b ∈ H.assumed, b.says.mayEnd = false)
    (there : a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) fs))
    (tree : a.Holds x H.caller base own E s fs (H.fars base own s) touch k → Sure vectors plan env scope (H.fars base own s) lands top (fun _ _ => False) [] s) :
    ∃ how, ∃ d ∈ a.places how, ∃ h v, Comes H.outside (H.fars base own s) own E s a.entry how (base + BitVec.ofNat 64 d) (a.entry.start base s) h v ∧
      Owed E s a.entry how (a.entry.start base s) a.room v ∧ (a.contract x H.caller base own h).Owes a.room E v := by
  refine Classical.byContradiction fun no => (tree fun nz => ⟨(there nz).1, (there nz).2, fun how d md h v came owed owes _ => (no ⟨how, d, md, h, v, came, owed, owes⟩).elim⟩).nowhere ?_
  exact H.called_back back
/-- A way with fewer returns is a way. -/
theorem Passed.of_only {H : Header} {base : BitVec 64} {own : Own} {P : History → State → State → Dealt → Prop} (p : Passed (H.fars base (own.only P) s) E s h u) : Passed (H.fars base own s) E s h u := by
  induction p with
  | start => exact .start
  | on _ w ih => exact .on ih (H.fars_inside base (own.only P) own s ▸ w)
  | @back h k f how u v t r _ hit ne place go ret ih =>
    obtain ⟨b, hb, rfl⟩ := H.fars_called hit place
    exact .back (f := Assumption.far base own s b) ih (H.fars_get hb) ne place go ret.of_only
theorem Comes.of_only {H : Header} {base pc target : BitVec 64} {own : Own} {P : History → State → State → Dealt → Prop} {o : Outside} {e : Entry} {how : How}
    (c : Comes o (H.fars base (own.only P) s) (own.only P) E s e how pc target h v) : Comes o (H.fars base own s) own E s e how pc target h v := by
  obtain ⟨u, passed, here, go, stays⟩ := c
  exact ⟨u, passed.of_only, here, go, stays⟩
theorem contract_only (a : Assumption) (x : a.says.Model) (us : Caller) (base : BitVec 64) (own : Own) (P : History → State → State → Dealt → Prop) (h : History) :
    a.contract x us base (own.only P) h = a.contract x us base own h := by
  obtain ⟨_, _, _, _, _, _, o, w⟩ := a
  cases w with
  | library f => cases f <;> cases o with | quiet => rfl | system b => cases b <;> rfl
  | described d | dealing d _ => cases o with | quiet => rfl | system b => cases b <;> rfl
theorem Kept.only {o : Outside} {signs : Bool} {how : How} {c : Library.Contract} {room : Nat} {t : State} {own : Own} {P : History → State → State → Dealt → Prop} (kept : Kept o signs how c E room v t own h) : Kept o signs how c E room v t (own.only P) h := by
  cases o with
  | quiet => cases how <;> exact kept
  | system b =>
    cases how with
    | last => exact { kept with }
    | call | inner => exact ⟨kept.1, { kept.2.1 with }, kept.2.2⟩
theorem Own.GoesOn.only {own : Own} {P : History → State → State → Dealt → Prop} {c : Call} {o : Outside} (goes : own.GoesOn h c o) : (own.only P).GoesOn h c o := by
  cases o with
  | quiet => exact goes
  | system b =>
    cases b with
    | none | takes _ => exact goes
    | gives z al => exact goes.imp id fun ⟨m, n⟩ => ⟨m, { n with }⟩
    | moves r z al => exact goes.imp id fun ⟨⟨m, n⟩, rest⟩ => ⟨⟨m, { n with }⟩, rest⟩
    | told may al => exact ⟨goes.1, goes.2.1, goes.2.2.1.imp fun bs n => ⟨n.1, { n.2 with }⟩, goes.2.2.2⟩
/-- What holds of a library holds of one with fewer returns, as long as each call that our function makes can still come back. -/
theorem Assumption.Holds.only {H : Header} {base : BitVec 64} {own : Own} {k : Nat} {a : Assumption} {x : a.says.Model} {fs : List Code} {touch : History → BitVec 64 → Prop} {P : History → State → State → Dealt → Prop}
    (holds : a.Holds x H.caller base own E s fs (H.fars base own s) touch k) (stays : a.says.mayEnd = false)
    (still : ∀ how, ∀ d ∈ a.places how, ∀ h v, Comes H.outside (H.fars base (own.only P) s) (own.only P) E s a.entry how (base + BitVec.ofNat 64 d) (a.entry.start base s) h v →
      Owed E s a.entry how (a.entry.start base s) a.room v → (a.contract x H.caller base own h).Owes a.room E v →
        (H.caller.allocates = true → ∀ q, (a.contract x H.caller base own h).Changes v q → own.bytes h q ∨ own.Taken h v a.outside q ∨ touch h q) → ∃ t r, Returns a.outside E v t r (own.only P) h) :
    a.Holds x H.caller base (own.only P) E s fs (H.fars base (own.only P) s) touch k := by
  intro nz
  obtain ⟨code, apart, each⟩ := holds nz
  refine ⟨code, apart, fun how d md h v came owed owes chg => ?_⟩
  rw [contract_only] at owes chg ⊢
  obtain ⟨answers, on⟩ := each how d md h v came.of_only owed owes chg
  rw [stays] at answers ⊢
  refine ⟨⟨still how d md h v came owed owes chg, fun t r ret => (answers.2 t r ret.of_only).only⟩, fun t r ret => ?_⟩
  obtain ⟨goes, fits⟩ := on t r ret.of_only
  exact ⟨goes.only, fits⟩

/-! ## A call of which something more is known -/
/-- The step into a function ends at its first instruction. -/
theorem Goes.pc {e : Entry} {jump : Bool} {target : BitVec 64} (go : Goes E e jump target u v) : v.regs._PC = target := by
  cases e <;> cases jump <;> first | exact go.there.1 | exact go.there.pc | exact go.2.1.1 | exact go.2.1.pc
theorem Comes.pc {o : Outside} {fars : List Far} {own : Own} {e : Entry} {how : How} {pc target : BitVec 64} (c : Comes o fars own E s e how pc target h v) : v.regs._PC = target := by
  obtain ⟨u, _, _, go, _⟩ := c
  exact go.pc
/-- If every assumed function comes back, some run comes to a good end; each call on it began at the first instruction of the function with its number, and came back as `Returns` says. -/
theorem Sure.somewhere {Done : History → State → Prop} (all : ∀ (k : Nat) (f : Far) (how : How) (pc : BitVec 64), fars[k]? = some f → pc ∈ f.places how → f.mayEnd = false) (sure : Sure vectors plan env scope fars lands top Done h s) :
    ∃ g t, Done g t ∧ ∀ c h', c :: h' <:+ g → c :: h' <:+ h ∨ ∃ f, fars[c.number]? = some f ∧ c.first.regs._PC = f.target ∧ Returns f.outside (env h') c.first c.back c.dealt f.own h' := by
  have stays {k : Nat} {f : Far} {how : How} {pc : BitVec 64} (at_ : fars[k]? = some f) (place : pc ∈ f.places how) : f.mayEnd ≠ true := by rw [all k f how pc at_ place]; nofun
  have one {h : History} {k : Nat} {f : Far} {v t : State} {r : Dealt} {c : Call} {h' : History} (at_ : fars[k]? = some f) (pc : v.regs._PC = f.target) (ret : Returns f.outside (env h) v t r f.own h) (l : c :: h' <:+ ⟨k, v, t, r⟩ :: h) :
      c :: h' <:+ h ∨ ∃ f, fars[c.number]? = some f ∧ c.first.regs._PC = f.target ∧ Returns f.outside (env h') c.first c.back c.dealt f.own h' := by
    rcases List.suffix_cons_iff.mp l with e | l
    · cases e; exact .inr ⟨f, at_, pc, ret⟩
    · exact .inl l
  induction sure with
  | done d => exact ⟨_, _, d, fun _ _ l => .inl l⟩
  | own _ _ ih => exact ih
  | land _ _ ih => exact ih
  | far at_ _ _ go _ _ ret _ ih =>
    obtain ⟨t, r, ret⟩ := ret
    obtain ⟨g, w, d, each⟩ := ih t r ret
    exact ⟨g, w, d, fun c h' l => (each c h' l).elim (one at_ go.pc ret) .inr⟩
  | last at_ _ go _ _ _ ret d =>
    obtain ⟨t, r, ret⟩ := ret
    exact ⟨_, _, d t r ret, fun _ _ l => one at_ go.pc ret l⟩
  | farEnd at_ ends _ place _ _ _ _ _ => exact (stays at_ place ends).elim
  | lastEnd at_ ends place _ _ _ _ _ => exact (stays at_ place ends).elim
/-- THE CALL IS REACHED, AND `P` HOLDS THERE, in the state at its first instruction: the number of bytes it asks for, for example, without which nobody can say that a block fits. `own`: a library that keeps the assumption about `a` (`holds`; `own_gives` has one). `Q`: the returns that the tree has to look at, for example only NULL; each call must still be able to come back so (`still`).
The end of the tree: a call number `k` has come back that began with `P`, or a call has come back in a way that `Q` leaves out. So the tree ends where the rule of the call hands over a return, and that rule says how the call began. -/
theorem Header.reached_with (H : Header) {base : BitVec 64} {own : Own} {k : Nat} {a : Assumption} {x : a.says.Model} {fs : List Code} {touch : History → BitVec 64 → Prop} (Q : History → State → State → Dealt → Prop) (P : History → State → Prop)
    (back : ∀ b ∈ H.assumed, b.says.mayEnd = false) (get : H.assumed[k]? = some a) (system : a.outside ≠ .quiet)
    (holds : a.Holds x H.caller base own E s fs (H.fars base own s) touch k)
    (still : ∀ how, ∀ d ∈ a.places how, ∀ h v, Comes H.outside (H.fars base own s) own E s a.entry how (base + BitVec.ofNat 64 d) (a.entry.start base s) h v →
      Owed E s a.entry how (a.entry.start base s) a.room v → (a.contract x H.caller base own h).Owes a.room E v →
        (H.caller.allocates = true → ∀ q, (a.contract x H.caller base own h).Changes v q → own.bytes h q ∨ own.Taken h v a.outside q ∨ touch h q) → ∃ t r, Returns a.outside E v t r (own.only Q) h)
    (tree : ∀ own', own' = own.only (fun h v t r => Q h v t r ∧ ¬ (v.regs._PC = a.entry.start base s ∧ P h v)) → a.Holds x H.caller base own' E s fs (H.fars base own' s) touch k →
      Sure vectors plan env scope (H.fars base own' s) lands top (fun g _ => ∃ c h, c :: h <:+ g ∧ (c.number = k ∧ P h c.first ∨ (∃ b, H.assumed[c.number]? = some b ∧ b.outside ≠ .quiet) ∧ ¬ Q h c.first c.back c.dealt)) [] s) :
    ∃ how, ∃ d ∈ a.places how, ∃ h v, Comes H.outside (H.fars base own s) own E s a.entry how (base + BitVec.ofNat 64 d) (a.entry.start base s) h v ∧
      Owed E s a.entry how (a.entry.start base s) a.room v ∧ (a.contract x H.caller base own h).Owes a.room E v ∧ P h v := by
  refine Classical.byContradiction fun no => ?_
  have more := tree _ rfl (holds.only (back a (List.mem_of_getElem? get)) fun how d md h v came owed owes chg => by
    obtain ⟨t, r, ret⟩ := still how d md h v came.of_only owed owes chg
    have new : ¬ P h v := fun p => no ⟨how, d, md, h, v, came.of_only, owed, owes, p⟩
    refine ⟨t, r, ?_⟩
    revert ret
    cases a.outside with
    | quiet => exact id
    | system b => exact fun ret => ⟨ret.1, ⟨ret.2.1.1, ret.2.1.2, fun n => new n.2⟩, ret.2.2⟩)
  obtain ⟨g, t, ⟨c, h, l, end_⟩, each⟩ := more.somewhere (H.called_back back)
  rcases each c h l with e | ⟨f, hit, pc, ret⟩
  · exact absurd (List.eq_nil_of_suffix_nil e) (List.cons_ne_nil _ _)
  rcases end_ with ⟨number, p⟩ | ⟨⟨b, hb, sys⟩, no⟩
  case inr =>
    rw [H.fars_get hb] at hit
    cases hit
    have ret : Returns b.outside _ _ _ _ _ _ := ret
    revert ret
    revert sys
    cases b.outside with
    | quiet => exact fun n => absurd rfl n
    | system b => exact fun _ ret => no ret.2.1.2.1
  rw [number, H.fars_get get] at hit
  cases hit
  have pc : c.first.regs._PC = a.entry.start base s := pc
  revert ret
  show Returns a.outside _ _ _ _ _ _ → False
  revert system
  cases a.outside with
  | quiet => exact fun n => absurd rfl n
  | system b => exact fun _ ret => ret.2.1.2.2 ⟨pc, p⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
