/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.JointOfVars
/-! A finished `Works` is a `WorksJoint`. Here the model sees the whole state, there only x0 to x7: `Named` says that it looks at nothing else. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame IsaWitness.Std
set_option autoImplicit false

variable {code : BitVec 64 → Code} {reaches : BitVec 64 → List Code} {blocks : List Block} {arrays : List ArrayArg}
  {inputs : List RegBits} {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}

/-- The header of a function that calls no assumed one, without program data. -/
abbrev plainHeader (code : BitVec 64 → Code) (reaches : BitVec 64 → List Code) (blocks : List Block) (arrays : List ArrayArg)
    (inputs : List RegBits) (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits) : Header :=
  varsHeader false code reaches [] [] blocks arrays inputs meet free18 kept answer results
/-- The end: the result, the structs and the arrays are those that the model gives. That all other memory and the kept registers are as before, the claim says by itself. -/
def plainEnd (value : Args → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) (x : (plainHeader code reaches blocks arrays inputs meet free18 kept answer results).Seen)
    (m : (plainHeader code reaches blocks arrays inputs meet free18 kept answer results).Held) : End (plainHeader code reaches blocks arrays inputs meet free18 kept answer results) :=
  let out := value x.x m.blocks m.arrays
  .returns ⟨out.1, (), ⟨out.2.1, out.2.2, (), (), (), ()⟩, []⟩

/-- An argument read from the state is the one that the joint model gets, cut to its width. -/
theorem arg_args (s : State) (r : Fin 8) {w : Nat} (h : w ≤ 64) : arg w s r = (argsOf s r).setWidth w := by
  show _ = (arg 64 s r).setWidth w
  rw [arg_low s r (by omega) h, arg_low s r (by omega) (Nat.le_refl 64), BitVec.setWidth_eq]
/-- `f` looks at the state only through x0 to x7, as `g` says. For a model that reads arguments by `arg`: `fun _ => rfl`. -/
def Named {α : Type} (f : State → α) (g : Args → α) : Prop := ∀ s, f s = g (argsOf s)

theorem varsOfPlain {base : BitVec 64} {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat} {steps : Option (State → Ins blocks → Rows arrays → Nat)}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays} {allowed' : Args → Ins blocks → Rows arrays → Prop} {stack' : Args → Ins blocks → Rows arrays → Nat}
    {steps' : Option (Args → Ins blocks → Rows arrays → Nat)} {value' : Args → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (na : Named allowed allowed') (ns : Named stack stack') (nk : steps = steps'.map fun k s => k (argsOf s)) (nv : Named value value') {f : Code} {fs : List Code}
    (works : Works f fs blocks arrays inputs meet free18 kept answer results allowed stack steps value) :
    WorksVars false base [] [] f fs blocks arrays inputs meet free18 kept answer results (fun x xs ys _ => allowed' x xs ys) (fun x xs ys _ => stack' x xs ys) (steps'.map fun k x xs ys _ => k x xs ys)
      (fun x xs ys _ => ((value' x xs ys).1, (value' x xs ys).2.1, (value' x xs ys).2.2, ())) := by
  intro plan E s l good det start _ _ ranges xs all ys supply zs _ may
  have w := works plan E s l good det start ranges xs all ys supply (by rw [na s]; exact may)
  rw [ns s, nv s, nk] at w
  simp only [constantAreas, variableAreas, List.map_nil, List.append_nil, Option.map_map] at w ⊢
  intro lent apart
  exact ended_mono (w lent apart) fun t ⟨g, V, at_, keeps, result, bits, others, b, a⟩ => ⟨g, V, at_, keeps, result, bits, others, b, a, trivial⟩

/-- The whole certificate, for a program with fixed addresses, with the same example call. `sound`: the header check of the joint claim, by `decide`. -/
theorem certified_ofPlain {anyOf : List (Slice × Ranges)} {shifts : List (Root × Nat × Nat)} {maxStack : Nat} {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {steps : Option (State → Ins blocks → Rows arrays → Nat)} {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays} {allowed' : Args → Ins blocks → Rows arrays → Prop}
    {stack' : Args → Ins blocks → Rows arrays → Nat} {steps' : Option (Args → Ins blocks → Rows arrays → Nat)} {value' : Args → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (c : Certified (code 0) (reaches 0) blocks arrays inputs meet free18 kept answer results anyOf shifts allowed stack maxStack steps value)
    (na : Named allowed allowed') (ns : Named stack stack') (nk : steps = steps'.map fun k s => k (argsOf s)) (nv : Named value value')
    (sound : (plainHeader code reaches blocks arrays inputs meet free18 kept answer results).sound maxStack = true) :
    CertifiedJoint (plainHeader code reaches blocks arrays inputs meet free18 kept answer results) (Choice := Unit) .fixed .back (fun _ => ()) anyOf shifts
      (fun x m => allowed' x.x m.blocks m.arrays) (fun x m => stack' x.x m.blocks m.arrays) maxStack (steps'.map fun k x m => k x.x m.blocks m.arrays) (fun _ => exactly (plainEnd value')) := by
  have limit : ∀ (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays), (∀ w ∈ inputs, w.ok s.regs.gpr) → All E s blocks xs → Supply E s arrays ys → allowed' (argsOf s) xs ys →
      stack' (argsOf s) xs ys ≤ maxStack ∧ stack' (argsOf s) xs ys % 16 = 0 := by
    intro E s xs ys ranges all supply may
    have b := c.bounded E s xs ys ranges all supply (by rw [na s]; exact may)
    rwa [ns s] at b
  have vars_ : CertifiedVars false 0 [] [] (code 0) (reaches 0) blocks arrays inputs meet free18 kept answer results anyOf shifts (fun x xs ys _ => allowed' x xs ys) (fun x xs ys _ => stack' x xs ys) maxStack
      (steps'.map fun k x xs ys _ => k x xs ys) (fun x xs ys _ => ((value' x xs ys).1, (value' x xs ys).2.1, (value' x xs ys).2.2, ())) := {
    sound := c.sound
    placed := ⟨rfl, by decide⟩
    constantsSound := by decide
    variablesSound := by decide
    outsideCode := nofun
    variablesOutside := nofun
    aligned := c.aligned
    dataAligned := rfl
    bounded := fun E s xs ys _ ranges all supply _ may => limit E s xs ys ranges all supply may
    told := c.told
    shiftsTold := c.shiftsTold
    satisfiable := by
      obtain ⟨plan, E, s, xs, ys, l, good, det, start, low, link, ranges, all, supply, may, sp, lent, most, full, apart, clear, ordinary⟩ := c.satisfiable
      rw [ns s] at lent most apart clear
      rw [na s] at may
      refine ⟨plan, E, s, xs, ys, (), l, good, det, start, low, link, nofun, nofun, ranges, all, supply, trivial, may, sp, lent, most, full, ?_, ?_, ordinary⟩
      · simpa [constantAreas, variableAreas] using apart
      · simpa [constantAreas, variableAreas] using clear
    works := varsOfPlain na ns nk nv c.works }
  have joint := certified_ofVars vars_ sound fun _ E s xs ys _ ranges all supply _ may => limit E s xs ys ranges all supply may
  rw [Option.map_map] at joint
  exact joint
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
