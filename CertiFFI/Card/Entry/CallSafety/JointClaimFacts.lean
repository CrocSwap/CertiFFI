/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.ThreadSteps
import CertiFFI.Card.Entry.CallSafety.NoMember
import CertiFFI.Card.Walk.Unguarded
/-! What the form gives when parts are left out: the claims of today. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- Realized returns with the same page tables discharge the additional promise. -/
theorem PagesStay.of_walks {o : Outside} {base : BitVec 64} {lands : List Nat}
    {v t : State} {rest : Prop} (w : Walks (seeReset v) (seeReset t)) (r : rest) :
    PagesStay o base lands v t rest := by
  cases lands with
  | nil => exact r
  | cons d ds =>
    cases o with
    | quiet => exact r
    | system => exact ⟨r, fun _ _ h => w.unguarded h⟩

open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary in
theorem ThreadSame.stays {v t : State} {rest : Prop} (same : ThreadSame v t) (kept : Bool) (r : rest) : ThreadStays kept v t rest := by
  cases kept with
  | false => exact r
  | true => exact ⟨r, same.1, same.2⟩

/-! ## With `quiet` each sentence that has room for new memory is the sentence of today -/
theorem atEnd_quiet : atEnd .quiet = fun _ => atState := rfl
theorem stays_quiet (P : BitVec 64 → Prop) (s t : State) : Stays .quiet P s t = Walks (seeReset s) (seeReset t) := rfl
/-- The wider sentence asks less. -/
theorem StaysFor.ofWalks {P : BitVec 64 → Prop} {s t : State} (w : Walks (seeReset s) (seeReset t)) : StaysFor P s t := ⟨fun _ _ h => w.normal h, fun _ _ _ h => h.carry w⟩
theorem outside_quiet (H : Header) (none : H.assumed = []) : H.outside = .quiet := by unfold Header.outside; rw [none]; rfl
theorem Assumption.HoldsLent.holds {a : Assumption} {value : a.says.Model} {us : Caller} {base : BitVec 64} {own : Own} {E : Env} {s : State} {fs : List Code} {fars : List Far} {touch writes : History → BitVec 64 → Prop} {k : Nat}
    (x : a.HoldsLent value us base own E s fs fars touch writes k) : a.Holds value us base own E s fs fars touch k := by
  unfold Assumption.HoldsLent at x; split at x
  · exact x
  · exact x.1
/-- Without a function that lends memory, our own steps may touch what they might before there was such a thing. -/
theorem scopeAll_own (H : Header) (lends : H.lends = false) : H.scopeAll = H.scope := by funext all bs h; simp [Header.scopeAll, lends]
theorem scope_quiet (H : Header) (quiet : H.allocates = false) (all : List Area) (bs : List (BitVec 64 × Nat)) (h : History) :
    H.scope all bs h = InAreas all := by simp [Header.scope, quiet]
theorem scopeAll_quiet (H : Header) (quiet : H.allocates = false) (lends : H.lends = false) (all : List Area) (bs : List (BitVec 64 × Nat)) (h : History) :
    H.scopeAll all bs h = InAreas all := by rw [scopeAll_own H lends, scope_quiet H quiet]
theorem tells_quiet (H : Header) (quiet : H.allocates = false) (bs : List (BitVec 64 × Nat)) (h : History) (t : State) (V : Bytes) :
    H.Tells bs h t V [] [] := by simp [Header.Tells, quiet]
/-- For the eight functions of today the contract is that of LibraryC.lean, at the library's bytes of the call. -/
theorem strlen_known (own : Own) (h : History) (v t : State) : ((Known.contract own h .strlen).Gives v t ↔ (Library.C.strlen (own.bytes h)).Gives v t) ∧ ∀ room E, (Known.contract own h .strlen).Owes room E v ↔ (Library.C.strlen (own.bytes h)).Owes room E v :=
  ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
/-- MEMORY FIXES the contents of `coded`, and so their number. -/
theorem CodedGiven.unique {c : CodedArg} (settled : c.Settled) {s : State} {xs ys : List (BitVec (1 * 8))} (x : CodedGiven c s xs) (y : CodedGiven c s ys) : xs = ys := by
  have pre : ∀ {us vs : List (BitVec (1 * 8))}, CodedGiven c s us → CodedGiven c s vs → us.length ≤ vs.length → us = vs := by
    intro us vs a b le
    have start : us = vs.take us.length := by
      apply List.ext_getElem
      · rw [List.length_take, Nat.min_eq_left le]
      · intro i h _
        rw [List.getElem_take]
        exact Option.some.inj ((a.bytes i h).symm.trans (b.bytes i (Nat.lt_of_lt_of_le h le)))
    have same : us.length = vs.length := Option.some.inj ((settled us vs a.complete (by rw [start]; exact List.take_prefix _ _)).symm.trans b.complete)
    rw [start, same, List.take_length]
  rcases Nat.le_total xs.length ys.length with h | h
  · exact pre x y h
  · exact (pre y x h).symm

/-- Without a variable of the thread the premise about the thread register is not there. -/
theorem Header.threadReadable_of {H : Header} {s : State} {rest : Prop} (still : H.threads = false) (r : rest) : H.threadReadable s rest := by
  unfold Header.threadReadable; rw [still]; exact r
theorem Header.threadReadable.rest {H : Header} {s : State} {rest : Prop} (r : H.threadReadable s rest) : rest := by
  unfold Header.threadReadable at r; split at r
  · exact r
  · exact r.1

section
variable {base : BitVec 64} {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)}
  {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}
/-- A header with nothing but what `Works` has, and what `WorksVars` has. -/
abbrev plain (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (meet : List (Nat × Nat × Meet))
    (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits) : Header :=
  { code := fun _ => f, reaches := fun _ => reaches, blocks, arrays, inputs, meet, free18, kept, answer, results }
abbrev withVars (signs : Bool) (data : List Constant) (vars : List Variable) (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (meet : List (Nat × Nat × Meet))
    (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits) : Header :=
  { code := fun _ => f, reaches := fun _ => reaches, blocks, arrays, inputs, meet, free18, kept, answer, results, signs, data, vars }

/-- EVERYTHING LEFT OUT: the public claim `Works`, for models that look at x0 to x7 and the contents. -/
theorem works_plain {allowed : Args → Ins blocks → Rows arrays → Prop} {stack : Args → Ins blocks → Rows arrays → Nat} {steps : Option (Args → Ins blocks → Rows arrays → Nat)}
    {value : Args → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (still : (blocks.any fun b => b.place.hasThread) = false) :
    WorksJoint (plain f reaches blocks arrays inputs meet free18 kept answer results) () base (fun c m => allowed c.x m.blocks m.arrays) (fun c m => stack c.x m.blocks m.arrays)
        (steps.map fun k c m => k c.x m.blocks m.arrays)
        (exactly fun c m => let r := value c.x m.blocks m.arrays; .returns ⟨r.1, (), ⟨r.2.1, r.2.2, (), (), (), ()⟩, []⟩) ↔
      Works f reaches blocks arrays inputs meet free18 kept answer results (fun s => allowed (argsOf s)) (fun s => stack (argsOf s))
        (steps.map fun k s => k (argsOf s)) (fun s => value (argsOf s)) := by
  constructor
  · rintro ⟨_, w⟩ plan E s l good det entry hi xs hx ys hy ha n all room apart
    have r := w plan E s l good det entry ⟨fun _ _ => False, 0, fun _ _ _ => False, fun _ => False, fun _ _ _ _ => False⟩ () ⟨xs, ys, (), (), (), (), ()⟩
      ⟨nofun, trivial, nofun, ⟨nofun, nofun, trivial, trivial, hi, hx, hy, trivial, trivial, trivial, trivial, Header.threadReadable_of still trivial⟩, ha, room, by
        simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, constantAreas, variableAreas, guardData, seen, all, n] using apart, nofun, nofun, nofun, nofun⟩
    simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, constantAreas, variableAreas, guardData, Ends, Header.inPieces, Header.threads, still, Header.fars, Header.allocates, Vectors.any, Others, Header.library, Header.enters,  Header.scopeAll, Header.scope, Header.lends, Header.mine, Header.outside, atEnd_quiet, Header.allocates, Header.Tells, Header.handed, Header.gone, Left.HoldsBut, plain, withVars, Left.Holds, AllStructsAfter, AllListsAfter, AllPoint, Errno.Holds, Header.errnoArea, Header.Holds, Header.replies, Header.Keeps, Header.endsByJump, exactly, seen, Vectors.args, Vectors.Control, Vectors.result,
      FloatResult.Holds, BlocksAfter, VariablesAfter, Option.map_map, Function.comp_def, seen, all, n] using r
  · intro w
    refine ⟨nofun, ?_⟩
    rintro plan E s l good det entry own h ⟨xs, ys, zs, _, _, _, _⟩ hs ⟨_, _, _, ⟨_, _, _, _, hi, hx, hy, _, _, _, _, _⟩, ha, room, apart, _⟩
    unfold hs at *
    have r := w plan E s l good det entry hi xs hx ys hy ha room (by
      simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, constantAreas, variableAreas, guardData, seen] using apart)
    simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, constantAreas, variableAreas, guardData, Ends, Header.inPieces, Header.threads, still, Header.fars, Header.allocates, Vectors.any, Others, Header.library, Header.enters,  Header.scopeAll, Header.scope, Header.lends, Header.mine, Header.outside, atEnd_quiet, Header.allocates, Header.Tells, Header.handed, Header.gone, Left.HoldsBut, plain, withVars, Left.Holds, AllStructsAfter, AllListsAfter, AllPoint, Errno.Holds, Header.errnoArea, Header.Holds, Header.replies, Header.Keeps, Header.endsByJump, exactly, seen, Vectors.args, Vectors.Control, Vectors.result,
      FloatResult.Holds, BlocksAfter, VariablesAfter, Option.map_map, Function.comp_def, seen] using r

/-- Signing, tables and variables: `WorksVars`. -/
theorem works_vars {signs : Bool} {data : List Constant} {vars : List Variable} {allowed : Args → Ins blocks → Rows arrays → Before vars → Prop}
    {stack : Args → Ins blocks → Rows arrays → Before vars → Nat} {steps : Option (Args → Ins blocks → Rows arrays → Before vars → Nat)}
    {value : Args → Ins blocks → Rows arrays → Before vars → answer.Value × Outs blocks × Results arrays × After vars}
    (still : (blocks.any fun b => b.place.hasThread) = false) :
    WorksJoint (withVars signs data vars f reaches blocks arrays inputs meet free18 kept answer results) () base (fun c m => allowed c.x m.blocks m.arrays m.vars)
        (fun c m => stack c.x m.blocks m.arrays m.vars) (steps.map fun k c m => k c.x m.blocks m.arrays m.vars)
        (exactly fun c m => let r := value c.x m.blocks m.arrays m.vars; .returns ⟨r.1, (), ⟨r.2.1, r.2.2.1, r.2.2.2, (), (), ()⟩, []⟩) ↔
      WorksVars signs base data vars f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value := by
  constructor
  · rintro ⟨_, w⟩ plan E s l good det entry sign fd hi xs hx ys hy zs hz ha n out all room apart
    have r := w plan E s l good det entry ⟨fun _ _ => False, 0, fun _ _ _ => False, fun _ => False, fun _ _ _ _ => False⟩ () ⟨xs, ys, zs, (), (), (), ()⟩
      ⟨sign, trivial, nofun, ⟨fd, nofun, trivial, trivial, hi, hx, hy, trivial, hz, trivial, trivial, Header.threadReadable_of still trivial⟩, ha, room, by
        simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, constantAreas, guardData, seen, all, n] using apart, nofun, nofun, nofun, nofun⟩
    simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, constantAreas, guardData, Ends, Header.inPieces, Header.threads, still, Header.fars, Header.allocates, Vectors.any, Others, Header.library, Header.enters,  Header.scopeAll, Header.scope, Header.lends, Header.mine, Header.outside, atEnd_quiet, Header.allocates, Header.Tells, Header.handed, Header.gone, Left.HoldsBut, plain, withVars, Left.Holds, AllStructsAfter, AllListsAfter, AllPoint, Errno.Holds, Header.errnoArea, Header.Holds, Header.replies, Header.Keeps, Header.endsByJump, exactly, seen, Vectors.args, Vectors.Control, Vectors.result,
      FloatResult.Holds, Option.map_map, Function.comp_def, seen, all, n, out] using r
  · intro w
    refine ⟨nofun, ?_⟩
    rintro plan E s l good det entry own h ⟨xs, ys, zs, _, _, _, _⟩ hs ⟨sign, _, _, ⟨fd, _, _, _, hi, hx, hy, _, hz, _, _, _⟩, ha, room, apart, _⟩
    unfold hs at *
    have r := w plan E s l good det entry sign fd hi xs hx ys hy zs hz ha room (by
      simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, constantAreas, guardData, seen] using apart)
    simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, constantAreas, guardData, Ends, Header.inPieces, Header.threads, still, Header.fars, Header.allocates, Vectors.any, Others, Header.library, Header.enters,  Header.scopeAll, Header.scope, Header.lends, Header.mine, Header.outside, atEnd_quiet, Header.allocates, Header.Tells, Header.handed, Header.gone, Left.HoldsBut, plain, withVars, Left.Holds, AllStructsAfter, AllListsAfter, AllPoint, Errno.Holds, Header.errnoArea, Header.Holds, Header.replies, Header.Keeps, Header.endsByJump, exactly, seen, Vectors.args, Vectors.Control, Vectors.result,
      FloatResult.Holds, Option.map_map, Function.comp_def, seen] using r
/-- The stack guard: `WorksGuarded`. -/
theorem works_guarded {signs : Bool} {slot : Nat} {data : List Constant} {allowed : Args → Ins blocks → Rows arrays → Prop} {stack : Args → Ins blocks → Rows arrays → Nat}
    {steps : Option (Args → Ins blocks → Rows arrays → Nat)} {value : Args → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (still : (blocks.any fun b => b.place.hasThread) = false) :
    WorksJoint { plain f reaches blocks arrays inputs meet free18 kept answer results with signs, data, guard := some slot } () base (fun c m => allowed c.x m.blocks m.arrays)
        (fun c m => stack c.x m.blocks m.arrays) (steps.map fun k c m => k c.x m.blocks m.arrays)
        (exactly fun c m => let r := value c.x m.blocks m.arrays; .returns ⟨r.1, (), ⟨r.2.1, r.2.2, (), (), (), ()⟩, []⟩) ↔
      WorksGuarded signs slot base data f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value := by
  have file : ∀ {s : State} {g v : BitVec 64}, FileData s 0 (guardedData base slot g v data) ↔ FileData s 0 (guardedData base slot g v []) ∧ FileData s base data := by
    intro s g v
    rw [← fileData_placed (base := base)]
    simp only [guardedData, FileData, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc]
  have two : ∀ {g v : BitVec 64}, constantAreas 0#64 (guardedData base slot g v data) = constantAreas 0#64 (guardedData base slot g v []) ++ constantAreas base data := by
    intro g v; have a := guardedAreas (base := base) (slot := slot) (guard := g) (v := v) (data := data); have b := guardedAreas (base := base) (slot := slot) (guard := g) (v := v) (data := []); exact a.trans (by rw [show constantAreas 0#64 (guardedData base slot g v []) = _ from b]; rfl)
  constructor
  · rintro ⟨_, w⟩ g v eight plan E s l good det entry _ fd hi xs hx ys hy ha n all room apart
    obtain ⟨sign, ha⟩ := ha
    have r := w plan E s l good det entry ⟨fun _ _ => False, 0, fun _ _ _ => False, fun _ => False, fun _ _ _ _ => False⟩ (g, v) ⟨xs, ys, (), (), (), (), ()⟩
      ⟨sign, trivial, nofun, ⟨(file.mp fd).2, nofun, ⟨eight, (file.mp fd).1⟩, trivial, hi, hx, hy, trivial, trivial, trivial, trivial, Header.threadReadable_of still trivial⟩, ha, room, by
        simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, variableAreas, guardData, seen, all, n, two] using apart, nofun, nofun, nofun, nofun⟩
    simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, variableAreas, guardData, Ends, Header.inPieces, Header.threads, still, Header.fars, Header.allocates, Vectors.any, Others, Header.library, Header.enters,  Header.scopeAll, Header.scope, Header.lends, Header.mine, Header.outside, atEnd_quiet, Header.allocates, Header.Tells, Header.handed, Header.gone, Left.HoldsBut, plain, withVars, Left.Holds, AllStructsAfter, AllListsAfter, AllPoint, Errno.Holds, Header.errnoArea, Header.Holds, Header.replies, Header.Keeps, Header.endsByJump, exactly, seen, Vectors.args, Vectors.Control, Vectors.result,
      FloatResult.Holds, VariablesAfter, Option.map_map, Function.comp_def, seen, EndedLibrary, all, n, two] using r
  · intro w
    refine ⟨nofun, ?_⟩
    rintro plan E s l good det entry own ⟨g, v⟩ ⟨xs, ys, zs, _, _, _, _⟩ hs ⟨sign, _, _, ⟨fd, _, ⟨eight, gd⟩, _, hi, hx, hy, _, _, _, _, _⟩, ha, room, apart, _⟩
    unfold hs at *
    have r := w g v eight plan E s l good det entry nofun (file.mpr ⟨gd, fd⟩) hi xs hx ys hy ⟨sign, ha⟩ room (by
      simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, variableAreas, guardData, seen, two] using apart)
    simpa [Header.allAreas, Header.argumentAreas, Header.structAreas, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, codedAreas, Header.errnoArea, Header.tables, variableAreas, guardData, Ends, Header.inPieces, Header.threads, still, Header.fars, Header.allocates, Vectors.any, Others, Header.library, Header.enters,  Header.scopeAll, Header.scope, Header.lends, Header.mine, Header.outside, atEnd_quiet, Header.allocates, Header.Tells, Header.handed, Header.gone, Left.HoldsBut, plain, withVars, Left.Holds, AllStructsAfter, AllListsAfter, AllPoint, Errno.Holds, Header.errnoArea, Header.Holds, Header.replies, Header.Keeps, Header.endsByJump, exactly, seen, Vectors.args, Vectors.Control, Vectors.result,
      FloatResult.Holds, VariablesAfter, Option.map_map, Function.comp_def, seen, EndedLibrary, two] using r
end
/-- `Sure` promises at least what a run in pieces promises: some way through leads to an end where `Done` holds. And it promises more: EVERY such way does. -/
inductive Way1 (vectors : Bool) (plan : AccessPlan) (env : History → Env) (scope : History → BitVec 64 → Prop) (fars : List Far) (lands : List (BitVec 64)) : History → State → History → State → Prop
  | nil (h : History) (s : State) : Way1 vectors plan env scope fars lands h s h s
  | own {h h' : History} {n : Nat} {s t u : State} : OwnRun vectors plan (env h) (scope h) n s t → Way1 vectors plan env scope fars lands h t h' u → Way1 vectors plan env scope fars lands h s h' u
  | far {h h' : History} {k : Nat} {f : Far} {how : How} {s v t u : State} {r : Dealt} : fars[k]? = some f → Goes (env h) f.entry how.jump f.target s v → Returns f.outside (env h) v t r f.own h →
      Way1 vectors plan env scope fars lands (⟨k, v, t, r⟩ :: h) t h' u → Way1 vectors plan env scope fars lands h s h' u
  | land {h h' : History} {s v u : State} : Landing plan (env h) lands s v → Way1 vectors plan env scope fars lands h v h' u → Way1 vectors plan env scope fars lands h s h' u
/-- Only if every assumed function comes back: with one that may end the program there need be no way to the end. -/
theorem Sure.way {vectors : Bool} {plan : AccessPlan} {env : History → Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {top : BitVec 64} {Done : History → State → Prop} {h : History} {s : State}
    (sure : Sure vectors plan env scope fars lands top Done h s) (back : fars.all (fun f => !f.mayEnd) = true := by rfl) : ∃ h' t, Way1 vectors plan env scope fars lands h s h' t ∧ Done h' t := by
  have never {k : Nat} {f : Far} (hit : fars[k]? = some f) (ends : f.mayEnd = true) : False := by
    have no := List.all_eq_true.mp back f (List.mem_of_getElem? hit)
    rw [ends] at no; cases no
  induction sure with
  | done d => exact ⟨_, _, .nil _ _, d⟩
  | own r _ ih => obtain ⟨h', t, w, d⟩ := ih; exact ⟨h', t, .own r w, d⟩
  | land l _ ih => obtain ⟨h', t, w, d⟩ := ih; exact ⟨h', t, .land l w, d⟩
  | far f _ _ g _ _ some _ ih => obtain ⟨t, r, back⟩ := some; obtain ⟨h', u, w, d⟩ := ih t r back; exact ⟨h', u, .far f g back w, d⟩
  | last f _ g _ _ _ some all => obtain ⟨t, r, back⟩ := some; exact ⟨_, t, .far (how := .last) f g back (.nil _ _), all t r back⟩
  | farEnd f e => exact (never f e).elim
  | lastEnd f e => exact (never f e).elim
/-- What is proved of the end may be weakened. -/
theorem Sure.mono {vectors : Bool} {plan : AccessPlan} {env : History → Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {top : BitVec 64} {Done Done' : History → State → Prop} {h : History} {s : State}
    (weaker : ∀ h t, Done h t → Done' h t) (sure : Sure vectors plan env scope fars lands top Done h s) : Sure vectors plan env scope fars lands top Done' h s := by
  induction sure with
  | done d => exact .done (weaker _ _ d)
  | own r _ ih => exact .own r ih
  | land l _ ih => exact .land l ih
  | far f x p g l d some _ ih => exact .far f x p g l d some ih
  | last f p g l d x some all => exact .last f p g l d x some fun t r b => weaker _ _ (all t r b)
  | farEnd f e x p g l d _ ih => exact .farEnd f e x p g l d ih
  | lastEnd f e p g l d x all => exact .lastEnd f e p g l d x fun t r b => weaker _ _ (all t r b)
/-- What is assumed of a function that comes back is more than what is assumed of one that may not. -/
theorem Behaves.answers {e : Bool} {o : Outside} {signs : Bool} {how : How} {c : Library.Contract} {E : Env} {room : Nat} {v : State} {own : Own} {h : History} (b : Behaves o signs how c E room v own h) : Answers e o signs how c E room v own h := by
  cases e with | false => exact b | true => exact b.2
/-- With the word or without it: what holds at each return that comes. -/
theorem Answers.each {e : Bool} {o : Outside} {signs : Bool} {how : How} {c : Library.Contract} {E : Env} {room : Nat} {v : State} {own : Own} {h : History} (b : Answers e o signs how c E room v own h) : ∀ t r, Returns o E v t r own h → Kept o signs how c E room v t own h := by
  cases e with | false => exact b.2 | true => exact b
/-- That a return comes is assumed only without the word. -/
theorem Answers.some {e : Bool} {o : Outside} {signs : Bool} {how : How} {c : Library.Contract} {E : Env} {room : Nat} {v : State} {own : Own} {h : History} (b : Answers e o signs how c E room v own h) (stays : e = false) : ∃ t r, Returns o E v t r own h := by
  subst stays; exact b.1
/-- `Sure.far` or `Sure.farEnd`, whichever the function's description allows: the step into an assumed function, for all rules. -/
theorem Sure.into {vectors : Bool} {plan : AccessPlan} {env : History → Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {top : BitVec 64} {Done : History → State → Prop} {h : History} {k : Nat} {f : Far} {how : How} {s v : State}
    (hit : fars[k]? = some f) (ne : how ≠ .last) (place : s.regs._PC ∈ f.places how) (go : Goes (env h) f.entry how.jump f.target s v) (log : f.entry.pointer = false → Recorded plan (env h) (scope h) 1 s v) (below : v.regs.SP_EL0.toNat < top.toNat)
    (some : f.mayEnd = false → ∃ t r, Returns f.outside (env h) v t r f.own h) (all : ∀ t r, Returns f.outside (env h) v t r f.own h → Sure vectors plan env scope fars lands top Done (⟨k, v, t, r⟩ :: h) t) : Sure vectors plan env scope fars lands top Done h s := by
  cases e : f.mayEnd with | false => exact .far hit ne place go log below (some e) all | true => exact .farEnd hit e ne place go log below all
/-- The same for a jump at the end. -/
theorem Sure.intoLast {vectors : Bool} {plan : AccessPlan} {env : History → Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {top : BitVec 64} {Done : History → State → Prop} {h : History} {k : Nat} {f : Far} {s v : State}
    (hit : fars[k]? = some f) (place : s.regs._PC ∈ f.places .last) (go : Goes (env h) f.entry true f.target s v) (log : f.entry.pointer = false → Recorded plan (env h) (scope h) 1 s v) (height : v.regs.SP_EL0 = top) (home : v.regs.gpr[30] = (env h).ret)
    (some : f.mayEnd = false → ∃ t r, Returns f.outside (env h) v t r f.own h) (all : ∀ t r, Returns f.outside (env h) v t r f.own h → Done (⟨k, v, t, r⟩ :: h) t) : Sure vectors plan env scope fars lands top Done h s := by
  cases e : f.mayEnd with | false => exact .last hit place go log height home (some e) all | true => exact .lastEnd hit e place go log height home all
/-- The two halves apart: that a return comes is to be shown only without the word. -/
theorem Answers.of {e : Bool} {o : Outside} {signs : Bool} {how : How} {c : Library.Contract} {E : Env} {room : Nat} {v : State} {own : Own} {h : History} (some : e = false → ∃ t r, Returns o E v t r own h) (each : ∀ t r, Returns o E v t r own h → Kept o signs how c E room v t own h) : Answers e o signs how c E room v own h := by
  cases e with | false => exact ⟨some rfl, each⟩ | true => exact each
/-- The new words about a called function give those of today (`Library.Behaves`), and today's give the new ones if the called function has only one return. -/
theorem behaves_old {own : Own} {h : History} {c : Library.Contract} {E : Env} {room : Nat} {v : State} (b : Behaves .quiet false .call c E room v own h) : Library.Behaves c E room v := by
  obtain ⟨⟨t, r, ⟨back, n, way⟩, hr⟩, each⟩ := b; exact ⟨n, t, back, way, (each t r ⟨⟨back, n, way⟩, hr⟩).1⟩
theorem behaves_new {own : Own} {h : History} {c : Library.Contract} {E : Env} {room : Nat} {v : State} (one : ∀ t u r r', Returns .quiet E v t r own h → Returns .quiet E v u r' own h → t = u) (b : Library.Behaves c E room v) :
    Behaves .quiet false .call c E room v own h := by
  obtain ⟨n, t, back, way, holds⟩ := b; exact ⟨⟨t, .none, ⟨back, n, way⟩, rfl⟩, fun u r other => one t u .none r ⟨⟨back, n, way⟩, rfl⟩ other ▸ ⟨holds, nofun⟩⟩
/-- One call in front of the history: for a listed one an answer more, for another one nothing. -/
theorem replies_listed {all : List Assumption} {e : Bool} {own : Own} {l : List Nat} {c : Call} {h : History} (here : c.number ∈ l) : repliesOf all e own l (c :: h) = repliesOf all e own l h ++ [⟨c.number, c.back.regs.gpr[0], c.back.regs.gpr[1], lane c.back 0 64, errnoIn e own c.back, c.dealt, leftBy all c⟩] := ite_eq_left here
theorem replies_other {all : List Assumption} {e : Bool} {own : Own} {l : List Nat} {c : Call} {h : History} (other : c.number ∉ l) : repliesOf all e own l (c :: h) = repliesOf all e own l h := ite_eq_right other
/-- The number of elements in `Reply.left` is the one that the claim gives the array. -/
theorem leftCount_given {a : ArrayArg} {E : Env} {v : State} {xs : List (BitVec (a.size * 8))} (given : ArrayGiven a E v xs) (settled : a.length.settled = true) : leftCount v a = some xs.length := by
  obtain ⟨size, place, length, use⟩ := a
  have count := given.count
  cases length <;> first | exact absurd settled Bool.false_ne_true | exact congrArg some count | exact congrArg some count.symm
/-- So each written array that is there stands in `Reply.left` with all its bytes. -/
theorem leftArray_given {a : ArrayArg} {E : Env} {v t : State} {xs : List (BitVec (a.size * 8))} (given : ArrayGiven a E v xs) (settled : a.length.settled = true) (some : a.place.address v ≠ 0) (use : a.use = .update ∨ a.use = .fill) :
    leftArray v t a = (List.range (a.size * xs.length)).map fun i => memory t (a.place.address v + BitVec.ofNat 64 i) := by
  unfold leftArray
  rw [ite_eq_right some, leftCount_given given settled]
  rcases use with u | u <;> rw [u]
/-- Lowest byte first, from byte 8 on. -/
example : Reply.word ⟨0, 0, 0, 0, none, .none, [(List.range 16).map fun i => some (BitVec.ofNat 8 i)]⟩ 0 8 8 = some 0x0F0E0D0C0B0A0908#64 := by decide
/-- One byte is missing: no number, and not one with a 0 in it. -/
example : Reply.word ⟨0, 0, 0, 0, none, .none, [(List.range 16).map fun i => if i = 12 then none else some (BitVec.ofNat 8 i)]⟩ 0 8 8 = none := by decide
/-- With no list of calls there is nothing to show of the calls. -/
theorem follows_none {H : Header} (none : H.listed = []) (base : BitVec 64) (own : Own) (E : Env) (value : H.Seen → H.Held → End H → Prop) (s : State) (m : H.Held) (h : History) : H.Follows base own E value s m h := by
  unfold Header.Follows; split
  · trivial
  · next no => exact absurd none no
/-- One lane of v`i` is what the recorded steps speak of. Rules should use this and never unfold `lane`. -/
theorem lane_bank (s : State) (i : Fin 32) (w : Nat) (h : w ≤ 128) : lane s i.val w = (IsaWitness.Std.Simd.bank s i).extractLsb' 0 w := by
  unfold lane
  rw [dite_eq_left i.isLt]
  have e : IsaWitness.Std.Simd.bank s i = (s.regs._Z[i]).extractLsb' 0 128 := by
    first | exact IsaWitness.Std.Simd.bank_eq s i | (unfold IsaWitness.Std.Simd.bank; simp [IsaWitness.Forms.Impl.SimdReg.readV])
  rw [e, BitVec.extractLsb'_extractLsb'_of_le (by omega)]
  simp
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
