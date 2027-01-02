/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.WorksVars
/-! A finished `WorksVars` is a `WorksJoint`: the function calls nobody, so the joint claim says the same in another order. Nothing is proved twice. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame IsaWitness.Std
set_option autoImplicit false

/-- The header of a function that calls no assumed one, with variables of the program. -/
abbrev varsHeader (signs : Bool) (code : BitVec 64 → Code) (reaches : BitVec 64 → List Code) (data : List Constant) (vars : List Variable) (blocks : List Block) (arrays : List ArrayArg)
    (inputs : List RegBits) (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits) : Header :=
  { signs, code, reaches, data, vars, blocks, arrays, inputs, meet, free18, kept, answer, results }

variable {signs : Bool} {base : BitVec 64} {code : BitVec 64 → Code} {reaches : BitVec 64 → List Code} {data : List Constant} {vars : List Variable} {blocks : List Block} {arrays : List ArrayArg}
  {inputs : List RegBits} {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}

/-- The end: the result, the structs, the variables and the arrays are those that the model gives. That all other memory and the kept registers are as before, the claim says by itself. -/
def varsEnd (value : Args → Ins blocks → Rows arrays → Before vars → answer.Value × Outs blocks × Results arrays × After vars)
    (x : (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results).Seen) (m : (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results).Held) :
    End (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results) :=
  let out := value x.x m.blocks m.arrays m.vars
  .returns ⟨out.1, (), ⟨out.2.1, out.2.2.1, out.2.2.2, (), (), ()⟩, []⟩

theorem ended_mono {steps : Option Nat} {plan : AccessPlan} {E : Env} {s : State} {scope : BitVec 64 → Prop} {P Q : State → Prop} (h : Ended steps plan E s scope P) (pq : ∀ t, P t → Q t) :
    Ended steps plan E s scope Q := by
  cases steps with
  | none => intro low link; obtain ⟨n, t, ran, log, stop, done⟩ := h low link; exact ⟨n, t, ran, log, stop, pq t done⟩
  | some n => intro low link; obtain ⟨t, ran, log, stop, done⟩ := h low link; exact ⟨t, ran, log, stop, pq t done⟩

theorem ofVars {allowed : Args → Ins blocks → Rows arrays → Before vars → Prop} {stack : Args → Ins blocks → Rows arrays → Before vars → Nat} {steps : Option (Args → Ins blocks → Rows arrays → Before vars → Nat)}
    {value : Args → Ins blocks → Rows arrays → Before vars → answer.Value × Outs blocks × Results arrays × After vars}
    (works : WorksVars signs base data vars (code base) (reaches base) blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (still : (blocks.any fun b => b.place.hasThread) = false := by rfl) :
    WorksJoint (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results) () base (fun x m => allowed x.x m.blocks m.arrays m.vars)
      (fun x m => stack x.x m.blocks m.arrays m.vars) (steps.map fun k x m => k x.x m.blocks m.arrays m.vars) (exactly (varsEnd value)) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨sign, _, _, ⟨file, _, _, _, ranges, all, supply, _, variables_, _, _, _⟩, may, lent, apart, _, _, _, _⟩ := prem
  have same : (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results).allAreas base s hid (stack (argsOf s) m.blocks m.arrays m.vars) m =
      ⟨true, below s (stack (argsOf s) m.blocks m.arrays m.vars), stack (argsOf s) m.blocks m.arrays m.vars⟩ ::
        (areas s blocks m.blocks ++ arrayAreas s arrays m.arrays ++ constantAreas base data ++ variableAreas base vars) := by
    simp [Header.allAreas, Header.argumentAreas, Header.structAreas, Header.tables, codedAreas, guardData, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, constantAreas]
  have ran := works plan E s l good det start sign (by simpa [Header.tables] using file) ranges m.blocks all m.arrays supply m.vars variables_ may lent
    (by have a := apart; rw [show (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results).errnoArea own = [] from rfl, List.append_nil] at a; exact same ▸ a)
  rw [← same] at ran
  have full := ran
  rw [← List.append_nil (Header.allAreas _ base s hid _ m)] at full
  rw [show (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results).inPieces = false from still]
  cases steps with
  | none =>
    refine ended_mono (steps := none) full fun t done => ?_
    obtain ⟨g, V, at_, keeps, result, bits, others, b, a, v⟩ := done
    exact ⟨nofun, _, rfl, nofun, g, V, rfl, at_, keeps, rfl, result, bits, trivial, trivial, others, b, a, v, trivial, trivial, trivial⟩
  | some k =>
    refine ended_mono (steps := some _) full fun t done => ?_
    obtain ⟨g, V, at_, keeps, result, bits, others, b, a, v⟩ := done
    exact ⟨nofun, _, rfl, nofun, g, V, rfl, at_, keeps, rfl, result, bits, trivial, trivial, others, b, a, v, trivial, trivial, trivial⟩

/-- No library is there: nothing is assumed. -/
def nobody : Own := { bytes := fun _ _ => False, errno := 0, given := fun _ _ _ => False, whole := fun _ => False, comes := fun _ _ _ _ => False }

/-- There is no assumption: said by the empty list itself. `nofun` finds it too, but first takes an assumption apart into all its fields, and that costs a thousand times as much, more with each new field. -/
local macro "nobody_" : term => `(by first | exact fun _ m => absurd m List.not_mem_nil | exact fun _ _ m => absurd m (by simp) | exact fun _ _ _ m => absurd m (by simp) | nofun)

/-- A header that the old claims accept has no variable of the thread. -/
theorem noThread_of_sound {maxStack : Nat} (sound : Works.headerSound blocks arrays inputs meet kept answer results maxStack = true) :
    (blocks.any fun b => b.place.hasThread) = false := by
  have quiet : noThreads blocks arrays = true := by
    cases q : noThreads blocks arrays with
    | true => rfl
    | false => simp only [Works.headerSound, q, Bool.and_false, Bool.or_false, Bool.false_and, Bool.false_eq_true] at sound
  simpa using (Bool.and_eq_true _ _ |>.mp quiet).1

/-- So the premise about the thread register is not there. -/
theorem varsReadable {maxStack : Nat} {s : State} (sound : Works.headerSound blocks arrays inputs meet kept answer results maxStack = true) :
    (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results).threadReadable s True := by
  have still : (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results).threads = false := noThread_of_sound sound
  unfold Header.threadReadable
  rw [still]
  trivial

/-- The whole certificate, for a program with fixed addresses, with the same example call. `sound`: the header check of the joint claim, by `decide`.
`bounded`: as in `CertifiedVars`, but for every load address, for so the joint claim asks it. -/
theorem certified_ofVars {anyOf : List (Slice × Ranges)} {shifts : List (Root × Nat × Nat)} {allowed : Args → Ins blocks → Rows arrays → Before vars → Prop}
    {stack : Args → Ins blocks → Rows arrays → Before vars → Nat} {maxStack : Nat} {steps : Option (Args → Ins blocks → Rows arrays → Before vars → Nat)}
    {value : Args → Ins blocks → Rows arrays → Before vars → answer.Value × Outs blocks × Results arrays × After vars}
    (c : CertifiedVars signs 0 data vars (code 0) (reaches 0) blocks arrays inputs meet free18 kept answer results anyOf shifts allowed stack maxStack steps value)
    (sound : (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results).sound maxStack = true)
    (bounded : ∀ (base : BitVec 64) (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays) (zs : Before vars), (∀ w ∈ inputs, w.ok s.regs.gpr) → All E s blocks xs → Supply E s arrays ys →
      VariablesGiven base E s vars zs → allowed (argsOf s) xs ys zs → stack (argsOf s) xs ys zs ≤ maxStack ∧ stack (argsOf s) xs ys zs % 16 = 0) :
    CertifiedJoint (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results) (Choice := Unit) .fixed .back (fun _ => ()) anyOf shifts
      (fun x m => allowed x.x m.blocks m.arrays m.vars) (fun x m => stack x.x m.blocks m.arrays m.vars) maxStack (steps.map fun k x m => k x.x m.blocks m.arrays m.vars) (fun _ => exactly (varsEnd value)) where
  sound := sound
  settled := nobody_
  fair := fun _ => trivial
  outside := ⟨⟨by simpa [Header.tables] using c.outsideCode, c.variablesOutside⟩, nobody_, nobody_⟩
  aligned := c.aligned
  byArguments := rfl
  dataAligned := by simpa using c.dataAligned
  bounded := by
    intro base E s own h m given may
    obtain ⟨_, _, _, _, ranges, all, supply, _, variables_, _, _, _⟩ := given
    exact bounded base E s m.blocks m.arrays m.vars ranges all supply variables_ may
  told := c.told
  shiftsTold := by simpa using c.shiftsTold
  returns := by
    obtain ⟨plan, E, s, xs, ys, zs, l, good, det, start, low, link, sign, file, ranges, all, supply, variables_, may, sp, lent, most, full, apart, clear, ordinary⟩ := c.satisfiable
    refine ⟨(), 0, plan, E, s, nobody, (), ⟨xs, ys, zs, (), (), (), ()⟩, ⟨rfl, by decide⟩, l, good, det, start, low, link, ⟨[], _, fun _ => rfl, rfl, trivial⟩, sign, nobody_, nobody_, trivial, nobody_, nobody_,
      ⟨by simpa [Header.tables] using file, nobody_, trivial, trivial, ranges, all, supply, trivial, variables_, trivial, trivial, varsReadable c.sound⟩, may, sp, lent, most, ?_, nobody_, nobody_, ?_, nobody_, nobody_, nobody_, fun _ => ⟨?_, ordinary, trivial, trivial, nobody_⟩, nobody_, List.Pairwise.nil⟩
    · simpa [Header.seen, Joint.seen, Header.allAreas, Header.argumentAreas, Header.structAreas, Header.tables, Header.errnoArea, codedAreas, guardData, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, constantAreas] using apart
    · simpa [Header.seen, Joint.seen, Header.argumentAreas, Header.structAreas, Header.tables, Header.errnoArea, codedAreas, guardData, Memory.structAreas, Memory.textAreas, Memory.bufferAreas, listAreas, constantAreas] using clear
    · simpa [Header.argumentAreas, codedAreas] using full
  leaves := nobody_
  pointers := nobody_
  uncounted := by rw [show (varsHeader signs code reaches data vars blocks arrays inputs meet free18 kept answer results).inPieces = false from noThread_of_sound c.sound]; rfl
  works := fun _ => ofVars c.works (noThread_of_sound c.sound)
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
