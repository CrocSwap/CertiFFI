/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimOwnGives
import CertiFFI.Card.Entry.CallSafety.JointClaimFars
/-! # The example of a function that asks for new memory
`Header.ExampleGives` stands BESIDE the certificate; the claim itself doesn't change. The judge writes the statement, for each assumed function number `k` that hands out memory: in ONE call in which everything stands that the claim asks but the assumptions, our function comes to its call of number `k`, with all that it owes, and there a new block of the size asked for fits.
Before this call only functions without system calls may have come back, and each of them answered as described. So a second malloc can't be shown this way.
`both_answers` puts it together with `own_gives`: one call and ONE memory of the library, all assumptions about functions with system calls hold, our function comes to its call of malloc, and both answers can come there: NULL, and the new block.
For a header with `slots` the same is said by `ExampleGivesBeside`, `new_answer_beside` and `both_answers_beside`.
WHAT IT DOES NOT SAY: that the assumptions about functions without system calls hold for calls that this example doesn't make; that a real malloc gives a block here. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- What `Header.Premises` asks, without the assumptions; besides, what every call begins with, code at the assumed functions, and `Distinct`.
`load`: the word of the certificate. It stands last and has a default, so that finished examples of movable files stay as they are; the judge always writes it. This is one load address, not nearly all: `Small` isn't asked here. Not asked here, but in `Example`: that an exit lies in no area. -/
structure Header.Ready (H : Header) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : List (BitVec 64 × Nat))
    (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (hid : Hidden H.guard) (m : H.Held) (load : Load := .anywhere) : Prop where
  placed : load.Placed base
  loaded : Loaded plan E (H.code base :: H.reaches base)
  safe : E.Safe
  det : CodeDet E.code
  here : At E (Layout.pc (H.code base).pc (H.code base).text 0) s
  low : E.ret.toNat < 2^55
  link : s.regs.gpr[30] = E.ret
  signs : H.signs = true → CanSign s
  vectors : H.vectors.any = true → Simd.Enabled s
  exits : ∀ e ∈ H.exits, ∃ w, E.code (e.start base) w
  there : ∀ a ∈ H.assumed, a.entry.start base s ≠ 0#64 → (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base))
  /-- Two lines of `Example`: code of a function named by its place lies in no area. -/
  clear : ∀ a ∈ H.assumed, a.entry.pointer = false → a.entry.start base s ≠ E.ret ∧ ∀ c ∈ H.allAreas base s hid (stack (H.seen s) m) m ++ H.errnoArea own, ∀ i < 4, ¬ Claim.bytes c.start c.size (a.entry.start base s + BitVec.ofNat 64 i)
  given : H.given base E s own hid m
  permits : allowed (H.seen s) m
  level : s.regs.SP_EL0.toNat % 16 = 0
  lent : stack (H.seen s) m ≠ 0 → StackGiven (stack (H.seen s) m) E s
  apart : ApartAll H.meet (H.allAreas base s hid (stack (H.seen s) m) m ++ H.errnoArea own)
  starts : own.Starts handed
  away : AwayOr own (stack (H.seen s) m) s handed (H.allAreas base s hid (stack (H.seen s) m) m)
  errno : ∀ i < 4, own.bytes [] (own.errno + BitVec.ofNat 64 i)
  heap : HeapGiven own E handed
  only : OnlyThese plan (H.code base :: H.reaches base)
  /-- With `slots`: and these places belong to the library's memory after all calls. Without them this is `H.landing base s` itself, and finished examples stay as they are. -/
  landing : H.fills base own (H.landing base s)
  distinct : H.Distinct base s

/-- Our function comes to its call of the assumed function `k`, `a`, with all that it owes, and begins it in `v`. -/
def Header.ComesTo (H : Header) (models : Models H.assumed) (base : BitVec 64) (E : Env) (s : State) (own : Own) (k : Nat) (a : Assumption) (x : a.says.Model) (how : How) (h : History) (v : State) : Prop :=
  Picks H.assumed models k a x ∧ a.entry.start base s ≠ 0#64 ∧
    (∃ d ∈ a.places how, Comes H.outside (H.fars base own s) own E s a.entry how (base + BitVec.ofNat 64 d) (a.entry.start base s) h v) ∧
    Owed E s a.entry how (a.entry.start base s) a.room v ∧ (a.contract x H.caller base own h).Owes a.room E v

/-- Only functions without system calls have come back so far. -/
def Header.QuietSoFar (H : Header) (h : History) : Prop := ∀ c ∈ h, ∃ b, H.assumed[c.number]? = some b ∧ b.outside = .quiet
/-- And each of them answered as described. `Kept .quiet` asks the same for a call and for a jump of a helper, so `.call` stands for both. -/
def Header.AsDescribed (H : Header) (models : Models H.assumed) (base : BitVec 64) (E : Env) (own : Own) (h : History) : Prop :=
  ∀ c ∈ h, ∃ b x, Picks H.assumed models c.number b x ∧ b.outside = .quiet ∧ Kept .quiet H.signs .call (b.contract x H.caller base own []) E b.room c.first c.back own []
theorem Header.AsDescribed.quiet {H : Header} {models : Models H.assumed} {base : BitVec 64} {E : Env} {own : Own} {h : History} (d : H.AsDescribed models base E own h) : H.QuietSoFar h :=
  fun c m => let ⟨b, _, p, q, _⟩ := d c m; ⟨b, p.get, q⟩

/-- There is ONE call in which everything stands that the claim asks but the assumptions (`Ready`), and in it a call of an assumed function, begun in a state `v` after the calls `h`, of which `shown` holds. `ExampleGives` here and `ExampleTold` in JointClaimTold.lean are this, each with its own `shown`. -/
def Header.InOneCall (H : Header) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (load : Load)
    (shown : BitVec 64 → Env → State → Own → (a : Assumption) → a.says.Model → How → History → State → Prop) : Prop :=
  ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (hid : Hidden H.guard) (m : H.Held),
    H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m load ∧ ∃ a x how h v, shown base E s own a x how h v

/-- FOR A HEADER IN WHICH A FUNCTION LENDS MEMORY (`lends`): all that was lent in the calls `h` of the example is as the claim assumes it (`LentWell`), each at the return of its own call. Otherwise the call that the example shows could be one that only a false answer before it leads to. -/
def Header.LentBefore (H : Header) (own : Own) (writes : History → BitVec 64 → Prop) (h : History) : Prop :=
  ∀ c k, (c :: k) <:+ h → ∀ a, H.assumed[c.number]? = some a → ∀ b ∈ a.lent c.back, LentWell own (c :: k) (writes (c :: k)) c.back b
/-- `InOneCall`, and what was lent before is as the claim assumes it. `which`: the library's memory that `shown` speaks of, made out of `own`; what was lent is asked for THAT one. `own` alone could be chosen empty after the first call where nothing in `shown` ties it. -/
def Header.InOneCallLending (H : Header) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (load : Load) (which : Own → Own)
    (shown : BitVec 64 → Env → State → Own → (a : Assumption) → a.says.Model → How → History → State → Prop) : Prop :=
  ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (hid : Hidden H.guard) (m : H.Held),
    H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m load ∧
      ∃ a x how h v, shown base E s own a x how h v ∧ H.LentBefore (which own) (H.writes (which own) (H.allAreas base s hid (stack (H.seen s) m) m ++ H.errnoArea own) (H.handed (handed (H.seen s) m))) h
/-- So everything that follows from `InOneCall` follows here, too. -/
theorem Header.InOneCallLending.plain {H : Header} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {handed : H.Seen → H.Held → List (BitVec 64 × Nat)} {load : Load} {which : Own → Own}
    {shown : BitVec 64 → Env → State → Own → (a : Assumption) → a.says.Model → How → History → State → Prop} (ex : H.InOneCallLending allowed stack handed load which shown) : H.InOneCall allowed stack handed load shown :=
  let ⟨base, plan, E, s, own, hid, m, ready, a, x, how, h, v, is, _⟩ := ex; ⟨base, plan, E, s, own, hid, m, ready, a, x, how, h, v, is⟩

/-- See the head of this file. `Own.calm`: before the call the library's memory is that of the start. -/
def Header.ExampleGives (H : Header) (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (load : Load := .anywhere) : Prop :=
  H.InOneCall allowed stack handed load fun base E s own a x how h v => ∃ z al p,
    H.ComesTo models base E s (own.calm own.comes) k a x how h v ∧ H.AsDescribed models base E own h ∧ a.outside = .system (.gives z al) ∧ Fitting E (own.bytes []) own.errno v p (z.of v) al
/-- `ExampleGives` for a header in which a function lends memory: `check` asks for this form there, and refuses the other one. -/
def Header.ExampleGivesLending (H : Header) (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (load : Load := .anywhere) : Prop :=
  H.InOneCallLending allowed stack handed load (fun own => own.calm own.comes) fun base E s own a x how h v => ∃ z al p,
    H.ComesTo models base E s (own.calm own.comes) k a x how h v ∧ H.AsDescribed models base E own h ∧ a.outside = .system (.gives z al) ∧ Fitting E (own.bytes []) own.errno v p (z.of v) al
/-- `new_answer` and `both_answers` hold for it through this. -/
theorem Header.ExampleGivesLending.plain {H : Header} {k : Nat} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {handed : H.Seen → H.Held → List (BitVec 64 × Nat)} {load : Load}
    (ex : H.ExampleGivesLending k models allowed stack handed load) : H.ExampleGives k models allowed stack handed load := Header.InOneCallLending.plain ex

/-! ## From one memory of the library to another with the same start -/
theorem Passed.other {H : Header} {base : BitVec 64} {E : Env} {s u : State} {own : Own} (own' : Own) {h : History}
    (p : Passed (H.fars base own s) E s h u) (quiet : H.QuietSoFar h) : Passed (H.fars base own' s) E s h u := by
  have inside := H.fars_inside base own own' s
  induction p with
  | start => exact .start
  | on _ w ih =>
    rw [inside] at w
    exact .on (ih quiet) w
  | @back h k f how u v t r _ hit ne place go ret ih =>
    obtain ⟨b, hb, q⟩ := quiet _ (List.mem_cons_self ..)
    have hb : H.assumed[k]? = some b := hb
    rw [Header.fars_get hb] at hit
    cases hit
    refine .back (f := Assumption.far base own' s b) (ih fun c m => quiet c (List.mem_cons_of_mem _ m)) (Header.fars_get hb) ne place go ?_
    simp only [Assumption.far, q] at ret ⊢
    exact ret

/-- The library's memory after `h`, as a memory that never changes. -/
def Own.now (own : Own) (h : History) : Own := ⟨fun _ => own.bytes h, own.errno, fun _ => own.given h, own.whole, fun _ _ _ _ => False⟩

theorem contract_now (a : Assumption) (x : a.says.Model) (us : Caller) (base : BitVec 64) (own : Own) (h : History) :
    a.contract x us base own h = a.contract x us base (own.now h) [] := by
  obtain ⟨_, _, _, _, _, _, o, w⟩ := a
  cases w with
  | library f => cases f <;> cases o with | quiet => rfl | system b => cases b <;> rfl
  | described d | dealing d _ => cases o with | quiet => rfl | system b => cases b <;> rfl

theorem quiet_same {H : Header} {own : Own} (goes : ∀ k a, H.assumed[k]? = some a → a.outside = .quiet → ∀ h v t r, own.GoesOn h ⟨k, v, t, r⟩ .quiet) :
    ∀ h, H.QuietSoFar h → own.bytes h = own.bytes [] ∧ own.given h = own.given []
  | [], _ => ⟨rfl, rfl⟩
  | c :: h, quiet => by
      obtain ⟨b, hb, q⟩ := quiet c (List.mem_cons_self ..)
      have step : own.Same h (c :: h) := goes c.number b hb q h c.first c.back c.dealt
      obtain ⟨x, y⟩ := quiet_same goes h fun c m => quiet c (List.mem_cons_of_mem _ m)
      exact ⟨(funext fun q => propext (step.1 q)).trans x, (funext fun p => funext fun m => propext (step.2 p m)).trans y⟩

theorem ErrnoGiven.move {own own' : Own} {E : Env} {s : State} (e : own'.errno = own.errno) (b : own'.bytes [] = own.bytes []) :
    ∀ {i : Bool} {x : Errno i}, ErrnoGiven own [] E s i x → ErrnoGiven own' [] E s i x
  | false, _, _ => trivial
  | true, _, g => by
      unfold ErrnoGiven at g ⊢
      rw [e, b]
      exact g

/-- What stands at the start looks at the library's memory only at its start. -/
theorem Header.Ready.move {H : Header} {load : Load} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {handed : List (BitVec 64 × Nat)}
    {base : BitVec 64} {plan : AccessPlan} {E : Env} {s : State} {own own' : Own} {hid : Hidden H.guard} {m : H.Held}
    (r : H.Ready allowed stack handed base plan E s own hid m load) (e : own'.errno = own.errno) (w : own'.whole = own.whole) (b : own'.bytes [] = own.bytes []) (g : own'.given [] = own.given []) (f : H.fills base own' True) :
    H.Ready allowed stack handed base plan E s own' hid m load := by
  have area : H.errnoArea own' = H.errnoArea own := by unfold Header.errnoArea; rw [e]
  have block : ∀ p q, own'.Block [] p q ↔ own.Block [] p q := fun p q => by unfold Own.Block; rw [g]
  refine { r with given := ?_, apart := by rw [area]; exact r.apart, clear := by rw [area]; exact r.clear, starts := ?_, away := ?_, errno := by rw [e, b]; exact r.errno, heap := ?_, landing := (H.fills_iff base own' _).2 ⟨((H.fills_iff base own _).1 r.landing).1, f⟩ }
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, er, rest⟩ := r.given
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, er.move e b, rest⟩
  · have := r.starts
    cases handed with
    | nil => unfold Own.Starts at this ⊢; rw [w, b]; exact this
    | cons => unfold Own.Starts at this ⊢; rw [w, b]; simp only [block]; exact this
  · have := r.away
    cases handed with
    | nil => unfold AwayOr AwayFrom at this ⊢; rw [w]; exact this
    | cons => unfold AwayOr AwayFrom at this ⊢; rw [w]; exact this
  · have t := r.heap.tidy
    exact ⟨⟨by rw [g]; exact t.pos, by rw [g]; exact t.one, by rw [g, b]; exact t.out, by rw [g]; exact t.apart⟩, by rw [g]; exact r.heap.given, r.heap.once, by rw [w]; exact r.heap.reach⟩

/-- `q` is a byte of a place in `slots`. -/
def Header.Slot (H : Header) (base q : BitVec 64) : Prop := ∃ d ∈ H.slots, Claim.bytes (base + BitVec.ofNat 64 d) 8 q
/-- The places in `slots` belong to the library's memory after all calls: `Header.fills`, said about bytes. -/
theorem Header.fills_slot (H : Header) (base : BitVec 64) (own : Own) : H.fills base own True ↔ ∀ h q, H.Slot base q → own.bytes h q := by
  unfold Header.fills Header.Slot
  split
  · rename_i none
    rw [none]
    exact ⟨fun _ _ _ x => (by obtain ⟨_, m, _⟩ := x; cases m), fun _ => trivial⟩
  · constructor
    · rintro ⟨_, all⟩ h q ⟨d, m, i, hi, rfl⟩
      exact all h d m i hi
    · exact fun all => ⟨trivial, fun h d m i hi => all h _ ⟨d, m, i, hi, rfl⟩⟩

/-- `ExampleGives` for a header with `slots`: the block that fits shows no byte of these places, too. -/
def Header.ExampleGivesBeside (H : Header) (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (load : Load := .anywhere) : Prop :=
  H.InOneCall allowed stack handed load fun base E s own a x how h v => ∃ z al p,
    H.ComesTo models base E s (own.calm own.comes) k a x how h v ∧ H.AsDescribed models base E own h ∧ a.outside = .system (.gives z al) ∧ Fitting E (own.bytes []) own.errno v p (z.of v) al ∧
      ∀ q, Claim.bytes p (max 1 (z.of v)) q → ¬ H.Slot base q
/-- `ExampleGivesBeside` for a header in which a function lends memory: `check` asks for this form there, and refuses the other one. -/
def Header.ExampleGivesBesideLending (H : Header) (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (load : Load := .anywhere) : Prop :=
  H.InOneCallLending allowed stack handed load (fun own => own.calm own.comes) fun base E s own a x how h v => ∃ z al p,
    H.ComesTo models base E s (own.calm own.comes) k a x how h v ∧ H.AsDescribed models base E own h ∧ a.outside = .system (.gives z al) ∧ Fitting E (own.bytes []) own.errno v p (z.of v) al ∧
      ∀ q, Claim.bytes p (max 1 (z.of v)) q → ¬ H.Slot base q
/-- `new_answer_beside` and `both_answers_beside` hold for it through this. -/
theorem Header.ExampleGivesBesideLending.plain {H : Header} {k : Nat} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {handed : H.Seen → H.Held → List (BitVec 64 × Nat)} {load : Load}
    (ex : H.ExampleGivesBesideLending k models allowed stack handed load) : H.ExampleGivesBeside k models allowed stack handed load := Header.InOneCallLending.plain ex

/-- For every header, also one with `slots`: these places stay the library's in every history. An allocator with the word "or it does not come back" never answers NULL, so there only the new block is said to be possible. -/
theorem new_answer_beside (H : Header) {load : Load} (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat))
    (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true) (fair : Each (fun a m => a.says.Fair m) H.assumed models) (ex : H.ExampleGivesBeside k models allowed stack handed load) :
    ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (hid : Hidden H.guard) (m : H.Held),
      H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m load ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      ∃ a x how h v z al p, H.ComesTo models base E s own k a x how h v ∧ H.AsDescribed models base E own h ∧ a.outside = .system (.gives z al) ∧
        (match a.says.mayEnd with | false => ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = 0#64 | true => True) ∧
        ∃ t r n, Returns a.outside E v t r own h ∧ arg 64 t 0 = p ∧ own.New (⟨k, v, t, r⟩ :: h) (own.bytes h) (own.given h) t p (z.of v) n al := by
  obtain ⟨base, plan, E, s, own, hid, m, ready, a, x, how, h, v, z, al, p, ⟨pick, nz, ⟨d, md, u, passed, here, go, stays⟩, owed, owes⟩, described, out, fit, none⟩ := ex
  have filled := (H.fills_slot base own).1 ((H.fills_iff base own _).1 ready.landing).2
  have quiet := described.quiet
  obtain ⟨own', e, w, b, g, kept, goes, holds, answers⟩ := own_gives_kept H models base own (H.Slot base) E s sound fair ready.placed.page ready.safe
    (fun a m _ => ready.there a m) (bounded_of_heap ready.heap ready.starts) ready.distinct (fun _ => ready.heap.tidy) ready.errno
  have w : own'.whole = own.whole := funext fun q => propext (w q)
  have b : own'.bytes [] = own.bytes [] := funext fun q => propext (b q)
  have g : own'.given [] = own.given [] := funext fun p => funext fun m => propext (g p m)
  obtain ⟨bh, gh⟩ := quiet_same goes h quiet
  have now : own'.now h = (own.calm own.comes).now h := by
    unfold Own.now Own.calm
    rw [bh, gh, b, g, e, w]
  have first : own'.now [] = own.now [] := by
    unfold Own.now
    rw [b, g, e, w]
  have described' : H.AsDescribed models base E own' h := by
    intro c mc
    obtain ⟨b1, x1, p1, q1, k1⟩ := described c mc
    refine ⟨b1, x1, p1, q1, ?_⟩
    rw [contract_now, first, ← contract_now]
    exact k1
  have owes' : (a.contract x H.caller base own' h).Owes a.room E v := by
    rw [contract_now, now, ← contract_now]
    exact owes
  have leaves : own'.leaves = (own.calm own.comes).leaves := by
    unfold Own.leaves Own.calm
    rw [w, e]
  have comes : Comes H.outside (H.fars base own' s) own' E s a.entry how (base + BitVec.ofNat 64 d) (a.entry.start base s) h v :=
    ⟨u, passed.other own' quiet, here, go, by rw [leaves]; exact stays⟩
  obtain ⟨null, block⟩ := answers k a x pick nz how h v owed owes' z al out
  obtain ⟨t, r, ret, at_⟩ := block p (by rw [bh, b, e]; exact fit) none
  refine ⟨base, plan, E, s, own', hid, m, ready.move e w b g ((H.fills_slot base own').2 fun h q x => kept q (filled [] q x) x h), holds, a, x, how, h, v, z, al, p, ⟨pick, nz, ⟨d, md, comes⟩, owed, owes'⟩, described', out, null, t, r, ?_⟩
  have hold := EachFrom.pick pick 0 (holds fun _ _ => True) (by rw [out]; nofun) nz
  have on := (hold.2.2 how d md h v comes owed owes' fun _ _ _ => .inr (.inr trivial)).2 t r ret
  rw [Nat.zero_add, out] at on
  rcases on.1 with ⟨zero, _⟩ | ⟨n, new⟩
  · exact absurd (at_.symm.trans zero) fit.some
  · have at' : arg 64 (⟨k, v, t, r⟩ : Call).back 0 = p := at_
    rw [at'] at new
    exact ⟨n, ret, at_, new⟩

/-- For every header. An allocator with the word "or it does not come back" never answers NULL, so there only the new block is said to be possible. -/
theorem new_answer (H : Header) {load : Load} (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat))
    (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true) (fair : Each (fun a m => a.says.Fair m) H.assumed models) (ex : H.ExampleGives k models allowed stack handed load)
    (bound : H.slots = [] := by rfl) :
    ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (hid : Hidden H.guard) (m : H.Held),
      H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m load ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      ∃ a x how h v z al p, H.ComesTo models base E s own k a x how h v ∧ H.AsDescribed models base E own h ∧ a.outside = .system (.gives z al) ∧
        (match a.says.mayEnd with | false => ∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = 0#64 | true => True) ∧
        ∃ t r n, Returns a.outside E v t r own h ∧ arg 64 t 0 = p ∧ own.New (⟨k, v, t, r⟩ :: h) (own.bytes h) (own.given h) t p (z.of v) n al := by
  obtain ⟨base, plan, E, s, own, hid, m, ready, a, x, how, h, v, z, al, p, came, described, out, fit⟩ := ex
  exact new_answer_beside H k models allowed stack handed sound fair ⟨base, plan, E, s, own, hid, m, ready, a, x, how, h, v, z, al, p, came, described, out, fit,
    fun _ _ x => by obtain ⟨_, mem, _⟩ := x; rw [bound] at mem; cases mem⟩

/-- Without the word both answers are possible: NULL, and the new block. -/
theorem both_answers (H : Header) {load : Load} (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat))
    (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true) (fair : Each (fun a m => a.says.Fair m) H.assumed models) (ex : H.ExampleGives k models allowed stack handed load)
    (stays : (H.assumed.all fun a => !a.says.mayEnd) = true := by rfl) (bound : H.slots = [] := by rfl) :
    ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (hid : Hidden H.guard) (m : H.Held),
      H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m load ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      ∃ a x how h v z al p, H.ComesTo models base E s own k a x how h v ∧ H.AsDescribed models base E own h ∧ a.outside = .system (.gives z al) ∧
        (∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = 0#64) ∧
        ∃ t r n, Returns a.outside E v t r own h ∧ arg 64 t 0 = p ∧ own.New (⟨k, v, t, r⟩ :: h) (own.bytes h) (own.given h) t p (z.of v) n al := by
  obtain ⟨base, plan, E, s, own, hid, m, ready, holds, a, x, how, h, v, z, al, p, comes, described, out, null, rest⟩ := new_answer H k models allowed stack handed sound fair ex bound
  have no : a.says.mayEnd = false := by simpa using List.all_eq_true.mp stays a (List.mem_of_getElem? comes.1.get)
  rw [no] at null
  exact ⟨base, plan, E, s, own, hid, m, ready, holds, a, x, how, h, v, z, al, p, comes, described, out, null, rest⟩

/-- `both_answers` for a header with `slots`. Without the word both answers are possible: NULL, and the new block. -/
theorem both_answers_beside (H : Header) {load : Load} (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat))
    (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true) (fair : Each (fun a m => a.says.Fair m) H.assumed models) (ex : H.ExampleGivesBeside k models allowed stack handed load)
    (stays : (H.assumed.all fun a => !a.says.mayEnd) = true := by rfl) :
    ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (hid : Hidden H.guard) (m : H.Held),
      H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m load ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
      ∃ a x how h v z al p, H.ComesTo models base E s own k a x how h v ∧ H.AsDescribed models base E own h ∧ a.outside = .system (.gives z al) ∧
        (∃ t r, Returns a.outside E v t r own h ∧ arg 64 t 0 = 0#64) ∧
        ∃ t r n, Returns a.outside E v t r own h ∧ arg 64 t 0 = p ∧ own.New (⟨k, v, t, r⟩ :: h) (own.bytes h) (own.given h) t p (z.of v) n al := by
  obtain ⟨base, plan, E, s, own, hid, m, ready, holds, a, x, how, h, v, z, al, p, comes, described, out, null, rest⟩ := new_answer_beside H k models allowed stack handed sound fair ex
  have no : a.says.mayEnd = false := by simpa using List.all_eq_true.mp stays a (List.mem_of_getElem? comes.1.get)
  rw [no] at null
  exact ⟨base, plan, E, s, own, hid, m, ready, holds, a, x, how, h, v, z, al, p, comes, described, out, null, rest⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
