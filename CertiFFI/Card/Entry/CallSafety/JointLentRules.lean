/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.Joint
import CertiFFI.Card.Entry.CallSafety.AccessWindow
/-! # Reading memory that a called function lends
A call of a function with `lends` comes back. What did it lend (`lent_one`, `lent_two`), what may be assumed of it (`HoldsLent.well`), and how does a proof read there: `LentWell.span` for the steps, `LentWell.readOK` for the bytes.
Lent memory stays in reach after later calls (`lent_stays`). That it still holds the same bytes follows from what each later call may change. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Way LowFloats Home Site Behind Lent)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
section
variable {H : Header} {a : Assumption} {c : Call} {h : History} {own : Own} {t : State}

/-- One piece at the answer itself, or at a fixed distance from it. -/
theorem Assumption.lent_one {plus minus size align : Nat} (one : a.lends = [⟨.result plus minus, size, align⟩]) (t : State) :
    a.lent t = if arg 64 t 0 = 0#64 then [] else [(arg 64 t 0 + BitVec.ofNat 64 plus - BitVec.ofNat 64 minus, size, align)] := by
  unfold Assumption.lent; rw [one]
  have e : lentFrom (memory t) (arg 64 t 0) [] [⟨.result plus minus, size, align⟩] = [(if arg 64 t 0 = 0#64 then none else some (arg 64 t 0 + BitVec.ofNat 64 plus - BitVec.ofNat 64 minus), size)] := rfl
  rw [e]; by_cases z : arg 64 t 0 = 0#64
  · rw [ite_eq_left z, ite_eq_left z]; rfl
  · rw [ite_eq_right z, ite_eq_right z]; rfl
/-- A piece, and a second one where the pointer leads that stands at its byte `o`. -/
theorem Assumption.lent_two {plus minus size align o size' align' : Nat} (two : a.lends = [⟨.result plus minus, size, align⟩, ⟨.behind 0 o, size', align'⟩]) (t : State) (some_ : arg 64 t 0 ≠ 0#64) :
    let p := arg 64 t 0 + BitVec.ofNat 64 plus - BitVec.ofNat 64 minus
    let q := number (memory t) (p + BitVec.ofNat 64 o) 8
    a.lent t = (p, size, align) :: if q = 0 then [] else [(q, size', align')] := by
  intro p q; unfold Assumption.lent; rw [two]
  have e : lentFrom (memory t) (arg 64 t 0) [] [⟨.result plus minus, size, align⟩, ⟨.behind 0 o, size', align'⟩] = [(some p, size), (if q = 0 then none else some q, size')] := by
    simp only [lentFrom]; rw [ite_eq_right (show ¬ arg 64 t 0 = 0 from some_)]; rfl
  rw [e]; by_cases z : q = 0
  · rw [ite_eq_left z, ite_eq_left z]; rfl
  · rw [ite_eq_right z, ite_eq_right z]; rfl

/-- The bytes of the one piece, as a reply shows them. -/
theorem Assumption.lentBytes_one {plus minus size align : Nat} (one : a.lends = [⟨.result plus minus, size, align⟩]) (t : State) (some_ : arg 64 t 0 ≠ 0#64) :
    a.lentBytes t = [(List.range size).map fun i => memory t (arg 64 t 0 + BitVec.ofNat 64 plus - BitVec.ofNat 64 minus + BitVec.ofNat 64 i)] := by
  unfold Assumption.lentBytes; rw [one]; simp only [lentFrom]; rw [ite_eq_right (show ¬ arg 64 t 0 = 0 from some_)]; rfl

/-- The bytes of two pieces, the second where the pointer leads that stands at byte `o` of the first. -/
theorem Assumption.lentBytes_two {plus minus size align o size' align' : Nat} (two : a.lends = [⟨.result plus minus, size, align⟩, ⟨.behind 0 o, size', align'⟩]) (t : State) (some_ : arg 64 t 0 ≠ 0#64) :
    let p := arg 64 t 0 + BitVec.ofNat 64 plus - BitVec.ofNat 64 minus
    let q := number (memory t) (p + BitVec.ofNat 64 o) 8
    a.lentBytes t = [(List.range size).map fun i => memory t (p + BitVec.ofNat 64 i), if q = 0 then [] else (List.range size').map fun i => memory t (q + BitVec.ofNat 64 i)] := by
  intro p q; unfold Assumption.lentBytes; rw [two]
  have e : lentFrom (memory t) (arg 64 t 0) [] [⟨.result plus minus, size, align⟩, ⟨.behind 0 o, size', align'⟩] = [(some p, size), (if q = 0 then none else some q, size')] := by
    simp only [lentFrom]; rw [ite_eq_right (show ¬ arg 64 t 0 = 0 from some_)]; rfl
  rw [e]; by_cases z : q = 0
  · rw [ite_eq_left z, ite_eq_left z]; rfl
  · rw [ite_eq_right z, ite_eq_right z]; rfl

/-- What may be assumed of everything that was lent: for a call that our function really makes, with all that it owes. -/
theorem Assumption.HoldsLent.well {value : a.says.Model} {us : Caller} {base : BitVec 64} {E : Env} {s v : State} {fs : List Code} {fars : List Far} {touch writes : History → BitVec 64 → Prop} {k d : Nat} {how : How} {r : Dealt} {b : BitVec 64 × Nat × Nat}
    (x : a.HoldsLent value us base own E s fs fars touch writes k) (start : a.entry.start base s ≠ 0#64) (place : d ∈ a.places how)
    (comes : Comes us.outside fars own E s a.entry how (base + BitVec.ofNat 64 d) (a.entry.start base s) h v) (owed : Owed E s a.entry how (a.entry.start base s) a.room v)
    (owes : (a.contract value us base own h).Owes a.room E v) (only : us.allocates = true → ∀ q, (a.contract value us base own h).Changes v q → own.bytes h q ∨ own.Taken h v a.outside q ∨ touch h q)
    (ret : Returns a.outside E v t r own h) (mem : b ∈ a.lent t) : LentWell own (⟨k, v, t, r⟩ :: h) (writes (⟨k, v, t, r⟩ :: h)) t b := by
  unfold Assumption.HoldsLent at x; split at x
  · rename_i none; simp [Assumption.lent, none] at mem
  · exact x.2 start how d place h v comes owed owes only t r ret b mem

theorem Header.lent_now {b : BitVec 64 × Nat × Nat} (hit : H.assumed[c.number]? = some a) (mem : b ∈ a.lent c.back) : (b.1, b.2.1) ∈ H.lent (c :: h) := by
  unfold Header.lent; rw [hit]; exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨b, mem, rfl⟩))
/-- What was lent stays in reach over every later call. -/
theorem Header.lent_stays {x : BitVec 64 × Nat} (mem : x ∈ H.lent h) : x ∈ H.lent (c :: h) := by
  conv => rhs; unfold Header.lent
  exact List.mem_append.mpr (.inr mem)
theorem Header.lends_of_lent {x : BitVec 64 × Nat} : ∀ {h : History}, x ∈ H.lent h → H.lends = true
  | [], mem => by simp [Header.lent] at mem
  | c :: h, mem => by
    unfold Header.lent at mem; rcases List.mem_append.mp mem with now | before
    · split at now
      · rename_i b hit
        obtain ⟨y, my, _⟩ := List.mem_map.mp now
        refine List.any_eq_true.mpr ⟨b, List.mem_of_getElem? hit, ?_⟩
        cases e : b.lends with
        | nil => simp [Assumption.lent, e] at my
        | cons => rfl
      · simp at now
    · exact Header.lends_of_lent before
/-- Our own steps may touch what was lent. -/
theorem Header.lent_scope {all : List Area} {hs : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat} {q : BitVec 64} (mem : x ∈ H.lent h) (inside : Claim.bytes x.1 x.2 q) : H.scopeAll all hs h q := by
  unfold Header.scopeAll; rw [Header.lends_of_lent mem]; exact .inr ⟨x, mem, inside⟩
/-- The part of a lent piece from byte `off` on, for a step that reads `len` bytes there. -/
theorem LentWell.span {writes : BitVec 64 → Prop} {b : BitVec 64 × Nat × Nat} {g : History} (w : LentWell own g writes t b) {all : List Area} {hs : List (BitVec 64 × Nat)} (mem : (b.1, b.2.1) ∈ H.lent h)
    {off len al : Nat} (fit : off + len ≤ b.2.1) (whole : al ∣ b.2.2) (at_ : al ∣ off) : CertiFFI.Card.Interrupt.SpanAt (H.scopeAll all hs h) (b.1 + BitVec.ofNat 64 off) len al := by
  have low := w.low
  have e : (b.1 + BitVec.ofNat 64 off).toNat = b.1.toNat + off := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by omega, ?_, fun i hi => Header.lent_scope mem ⟨off + i, by show off + i < b.2.1; omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩⟩
  rw [e]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans whole (Nat.dvd_of_mod_eq_zero w.aligned)) at_)
/-- The right to read a part of it. -/
theorem LentWell.part {writes : BitVec 64 → Prop} {b : BitVec 64 × Nat × Nat} {g : History} (w : LentWell own g writes t b) (off len : Nat) (fit : off + len ≤ b.2.1) : Access.ReadGrant t (b.1 + BitVec.ofNat 64 off) len := w.read.sub off len fit

/-- What stands there when the call comes back: some number, which a step can load. -/
theorem LentWell.load {writes : BitVec 64 → Prop} {b : BitVec 64 × Nat × Nat} {g : History} (w : LentWell own g writes t b) {V : Bytes} (same : ∀ q, Untagged q → V q = memory t q) (off n : Nat) (fit : off + n ≤ b.2.1) :
    ∃ z : BitVec (n * 8), Versions.wordView (memory t) (b.1 + BitVec.ofNat 64 off) n z ∧ ReadOK t V (b.1 + BitVec.ofNat 64 off) n z := by
  have part := w.part off n fit
  have view := (Versions.Present.bytes (V := memory t) (p := b.1 + BitVec.ofNat 64 off) (n := n) part.present)
  have word : Versions.wordView (memory t) (b.1 + BitVec.ofNat 64 off) n (Versions.pack (fun i => ((memory t (b.1 + BitVec.ofNat 64 off + BitVec.ofNat 64 i))).getD 0) n) :=
    Versions.View.packWord fun i hi => by rw [view i hi]; rfl
  exact ⟨_, word, fun j hj => (same _ (Library.untagged_at part.low hj)).trans (word j hj), part.normal, part.low⟩
/-- The same number in the words of the statement: `Reply.lent`. `row`: list `j` of `left`, the bytes of a piece of `size` bytes at `p`. -/
theorem Reply.word_at {r : Reply} {k size off n : Nat} {p : BitVec 64} {V : Bytes} {z : BitVec (n * 8)} (row : r.left[k]? = some ((List.range size).map fun i => V (p + BitVec.ofNat 64 i))) (fit : off + n ≤ size)
    (view : Versions.wordView V (p + BitVec.ofNat 64 off) n z) : r.word k off n = some z := by
  have bytes : (((List.range size).map fun i => V (p + BitVec.ofNat 64 i)).drop off).take n = (List.range n).map fun i => some (z.extractLsb' (8 * i) 8) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have hi : i < n := by simpa using h2
      have := view i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
      simpa using this
  unfold Reply.word
  simp only [row, Option.getD_some, bytes]
  rw [ite_eq_left (by simp)]
  refine congrArg some (BitVec.eq_of_getLsbD_eq fun j hj => ?_)
  have hi : j / 8 < n := by omega
  have lane := Versions.pack_byte (fun i => ((((List.range n).map fun i => some (z.extractLsb' (8 * i) 8))[i]?).join).getD 0) hi
  have bit := congrArg (fun x : BitVec 8 => x.getLsbD (j % 8)) lane
  simpa [hi, Nat.mod_lt, show 8 * (j / 8) + j % 8 = j by omega] using bit

end
/-! ## The way of our function when more memory comes into reach on it
`Rest` in JointClaimRules speaks of one fixed area. Here `scope h` is what our own steps may touch after the calls `h`. `origin` is where the way began, or where the last call came back: what was lent can be read from THERE on, and nothing is said of the time before.
For a header without an allocator and without system calls; otherwise `HeapRest` does the same. -/
section
variable {plan : AccessPlan} {E : Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop} {s origin : State} {h : History} {pc : BitVec 64} {out : StateSnap}
/-- Whoever stands at `pc` with registers and memory of `out`, after the calls `h`, comes to a good end. -/
def LentRest (plan : AccessPlan) (E : Env) (scope : History → BitVec 64 → Prop) (fars : List Far) (Done : History → State → Prop) (s origin : State) (h : History) (pc : BitVec 64) (out : StateSnap) : Prop :=
  ∀ u, Sofar fars E s h u → Walks (seeReset s) (seeReset origin) → At E pc u → atSnap origin out u → Sure false plan (fun _ => E) scope fars [] s.regs.SP_EL0 Done h u
/-- The beginning, as `Rest.ends`. -/
theorem LentRest.ends {far : Far} {more : List Far} {Good : (full : Bool) → History → State → Prop} (here : At E pc s) (snap : atSnap s out s)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → LentRest plan E scope (far :: more) (Good true) s s [] pc out)
    (noHeap : (far :: more).any (·.outside.allocates) = false := by rfl) : Ends false (far :: more) false [] none plan (fun _ => E) s scope Good :=
  fun _ low link => (rest low link s ⟨noHeap, .start, fun _ _ _ => rfl⟩ (.refl _) here snap).mono fun _ _ d => ⟨nofun, d⟩
/-- Own instructions, as `Rest.own`. -/
theorem LentRest.own {next : BitVec 64} {after : StateSnap} {n : Nat} (path : RecordedContractN plan E (scope h) n pc next (atSnap origin out) (atSnap origin after))
    (rest : LentRest plan E scope fars Done s origin h next after) : LentRest plan E scope fars Done s origin h pc out := by
  intro u sofar walk here snap
  obtain ⟨v, moved, there, snap', log⟩ := path u here snap
  exact .own (n := n) (t := v) ⟨moved, .inl log⟩ (rest v ⟨sofar.noHeap, sofar.passed.way sofar.noHeap (Library.quiet moved), low_trans sofar.floats (low_run moved)⟩ walk there snap')
/-- The return, as `Rest.finish`. -/
theorem LentRest.finish (good : E.Safe) (det : CodeDet E.code) (ret : Return.RetRow plan E pc) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (lr : out.g[30] = s.regs.gpr[30])
    (post : ∀ t, t.regs._PC = E.ret → LowFloats s t → Walks (seeReset s) (seeReset t) → atSnap origin out t → Done h t) : LentRest plan E scope fars Done s origin h pc out := by
  intro u sofar walk here snap
  obtain ⟨_, placed⟩ := ret.placed
  obtain ⟨t, moved, stop, snap', log⟩ := Recorded.stepReturn (P := scope h) (v := out) good det ret.code (by rwa [lr, link]) (lr.trans link) here snap placed
  exact .own (t := t) ⟨moved, .inl log⟩ (.done (post t stop (low_trans sofar.floats (low_run moved)) (walk.trans snap'.1) snap'))
/-- Over a BL, as `Rest.call`. `Also`: what else `assume` says of the return, above all that what was lent is as `LentWell` says. -/
theorem LentRest.call {Also : State → State → Prop} {k : Nat} {target : BitVec 64} {room : Nat} {c : Library.Contract} {signs : Bool} {distance : Nat} {own : Own} (good : E.Safe) (det : CodeDet E.code)
    (assume : ∀ v, Comes .quiet fars own E s (.at_ distance) .call pc target h v → Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      Behaves .quiet signs .call c E room v own h ∧ ∀ d r, Returns .quiet E v d r own h → Also v d)
    (site : CallSite plan E fars s k pc target room out) (owes : ∀ v, PathCall.Entry E target pc origin out v → c.Owes room E v)
    (rest : ∀ v d w, PathCall.Entry E target pc origin out v → c.Gives v d → Also v d → Walks (seeReset s) (seeReset d) → w.g = d.regs.gpr → (∀ q, Untagged q → w.V q = memory d q) → Behind room out (c.Changes v) w →
      LentRest plan E scope fars Done s d (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w) : LentRest plan E scope fars Done s origin h pc out := by
  intro u sofar walk here snap
  obtain ⟨f, some, quiet, name, aim, place⟩ := site.far
  obtain ⟨v, ent⟩ := Return.enter (scope := scope h) good det site.row ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have entry : PathCall.Entry E target pc origin out v := .ofEntered (u := u) ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  have height : v.regs.SP_EL0 = out.sp := ent.snap.2.2.1
  have calls : Library.Calls E target u v := ⟨ent.run, ent.cursor, by rw [link, here.1]⟩
  have goes : Goes E f.entry false target u v := by
    cases e : f.entry with
    | at_ d => exact calls
    | behind p => rw [e] at name; exact absurd name (by simp [Entry.pointer])
    | behindVar d => rw [e] at name; exact absurd name (by simp [Entry.pointer])
  obtain ⟨behaves, also⟩ := assume v ⟨u, sofar.passed, here, calls, walk.trans (snap.1.trans ent.snap.1)⟩
    ⟨ent.cursor, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact site.resume, by rw [height]; exact ((site.stack.carry walk).carry snap.1).carry ent.snap.1, by rw [height]; exact site.level⟩ (owes v entry)
  have below : v.regs.SP_EL0.toNat < s.regs.SP_EL0.toNat := by rw [height]; exact site.below
  refine .far (how := .call) some (by decide) (by rw [here.1]; exact place) (by rw [aim]; exact goes) (fun _ => ent.log) below (by rw [quiet]; exact behaves.1) ?_
  rw [quiet]
  intro d r came
  have also := also d r came
  obtain rfl : r = Dealt.none := came.2
  obtain ⟨back, _⟩ : Library.Back c E room v d ∧ (signs = true → Pac.SameKey v d) := behaves.2 d .none came
  classical
  let w : StateSnap := ⟨d.regs.gpr, out.sp, none, fun q => if Untagged q then memory d q else out.V q⟩
  have plain : ∀ q, Untagged q → w.V q = memory d q := fun q h => ite_eq_left h
  have home := walk.trans (snap.1.trans (ent.snap.1.trans back.walk))
  refine rest v d w entry back.gives also home rfl plain ⟨rfl, ?_, ?_⟩ d
    ⟨sofar.noHeap, sofar.passed.back (how := .call) some (by decide) (by rw [here.1]; exact place)
      (by rw [aim]; exact goes) (by rw [quiet]; exact came), low_trans (low_trans sofar.floats (low_run ent.run)) back.float⟩ home (link ▸ back.ready)
    ⟨.refl _, rfl, back.sp.trans height, trivial, fun q h => (plain q h).symm⟩
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    simp only [ent.snap.2.1]
    exact Return.link_arg pc out ⟨j, hj⟩ ne
  · intro q no far
    by_cases h : Untagged q
    · refine (plain q h).trans ((back.same q h no ?_).trans (ent.snap.2.2.2.2 q h))
      unfold Library.Stack
      rw [height]
      exact far
    · exact ite_eq_right h
end
#print axioms LentRest.call
#print axioms Assumption.HoldsLent.well
#print axioms LentWell.span
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
