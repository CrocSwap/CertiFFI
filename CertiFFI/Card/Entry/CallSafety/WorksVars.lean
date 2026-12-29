/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksWith
public import CertiFFI.Card.Entry.CallSafety.Anywhere
public import CertiFFI.Card.Entry.CallSafety.Arguments

/-! Definitions only.
The claim about a function that reads or writes VARIABLES of its program: C globals and `static` variables. It is `WorksWith` without assumed functions, and with a list
of variables. Without variables it says the same as `WorksWith` or, for a function that signs its return address, as `WorksSigned`.
A variable is given like a constant: by its distance from the load address `base`. Fixed addresses: base = 0. The difference: what stands in a variable at the call is not
known. The claim is about every content, and the model gets the content and says what stands there afterwards.

LEAN DOES NOT KNOW THE PROGRAM FILE. Acceptance must compare each variable with it: name, distance, size, and for `written` that the program may write there. A size that is too
large gives a true statement about bytes that are no part of the variable.

NOT SAID, beside what `Works` leaves open:
* anything about a run that is interrupted, or in which somebody else changes a variable: another thread, a signal handler, a device;
* what stands in a variable when the program starts, and that a content can really occur;
* anything about a call with a pointer argument into a variable, if one of the two is written;
* anything about a thread-local variable (`errno`): it stands at no distance from the load address, and acceptance must refuse it;
* that all variables of the program that the function touches are named: a pointer argument may lead to one that isn't. What is said is about bytes: it touches nothing outside
  the variables named here, the tables, the arguments and the stack. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-! ## Variables -/
/-- `size` bytes of the program's own data, `at_` bytes from the load address. `parts`: the number, the fields or the elements, as in a `Block`. The function may change it
if `written`. The name is for the reader and for acceptance: nothing in this file depends on it. -/
structure Variable where (name : String) (at_ size : Nat) (parts : List Part) (written : Bool)
def Variable.start (base : BitVec 64) (v : Variable) : BitVec 64 := base + BitVec.ofNat 64 v.at_
def Variable.use (v : Variable) : Use := match v.written with | true => .update | false => .read
/-- Contents of all variables at the call. -/
def Before : List Variable → Type | [] => Unit | v :: vs => Contents v.parts × Before vs
/-- Contents afterwards, of those that the function may change. For the others the model gives nothing: they stay as they are. -/
def After : List Variable → Type | [] => Unit | v :: vs => Back v.use false (Contents v.parts) × After vs

/-- What must hold at the call for a variable that contains `x`: its bytes are mapped, can be read, and are `x`. If the function may change it, they can be written, too. -/
structure VariableGiven (base : BitVec 64) (v : Variable) (E : Env) (s : State) (x : Contents v.parts) : Prop where
  some : v.start base ≠ 0
  low : base.toNat + v.at_ + v.size ≤ 2^55
  read : Access.ReadGrant s (v.start base) v.size ∧ Holds (memory s) (v.start base) v.parts x
  write : v.written = true → Access.WriteGrant E s (v.start base) v.size
def VariablesGiven (base : BitVec 64) (E : Env) (s : State) : (vs : List Variable) → Before vs → Prop
  | [], _ => True
  | v :: vs, x => VariableGiven base v E s x.1 ∧ VariablesGiven base E s vs x.2
def variableAreas (base : BitVec 64) (vs : List Variable) : List Area := vs.map fun v => ⟨v.written, v.start base, v.size⟩
/-- Each variable that the function may change contains what the model gives, and its bytes in no part are as before. -/
def VariablesAfter (base : BitVec 64) (s : State) (V : Bytes) : (vs : List Variable) → After vs → Prop
  | [], _ => True
  | v :: vs, y => (match Back.option v.use false y.1 with
      | some z => Holds V (v.start base) v.parts z ∧ ∀ j < v.size, ¬ inPart v.parts j →
          V (v.start base + BitVec.ofNat 64 j) = memory s (v.start base + BitVec.ofNat 64 j)
      | none => True) ∧ VariablesAfter base s V vs y.2

/-! ## The claim -/
/-- `WorksWith`, and for every content `zs` of the variables. `allowed`, `stack`, `steps` and `value` get x0 to x7, what the arguments point to, and `zs`, NOT the state: so
a model can use nothing that is not named here. The areas of the variables come last, so no position in `meet` moves, and the header check lets `meet` name none of them: a written
variable lies apart from the stack, the arguments, the tables and the other variables. That it lies apart from the code is no premise: `E.Safe` says it of every byte that may be written.
With `signs` the function signs its return address, and the premise of `WorksSigned` is added. -/
def WorksVars (signs : Bool) (base : BitVec 64) (data : List Constant) (vars : List Variable) (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg)
    (inputs : List RegBits) (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (allowed : Args → Ins blocks → Rows arrays → Before vars → Prop) (stack : Args → Ins blocks → Rows arrays → Before vars → Nat)
    (steps : Option (Args → Ins blocks → Rows arrays → Before vars → Nat))
    (value : Args → Ins blocks → Rows arrays → Before vars → answer.Value × Outs blocks × Results arrays × After vars) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| (signs = true → CanSign s) → FileData s base data →
    (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → ∀ zs, VariablesGiven base E s vars zs →
    allowed (argsOf s) xs ys zs →
    let n := stack (argsOf s) xs ys zs
    let out := value (argsOf s) xs ys zs
    let all := ⟨true, below s n, n⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys ++ constantAreas base data ++ variableAreas base vars)
    (n ≠ 0 → StackGiven n E s) → ApartAll meet all →
    Ended (steps.map fun k => k (argsOf s) xs ys zs) plan E s (InAreas all) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧
        answer.Holds s g out.1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧ OthersUnchanged s all V ∧
        BlocksAfter s V blocks xs out.2.1 ∧ ArraysAfter s V arrays ys out.2.2.1 ∧ VariablesAfter base s V vars out.2.2.2

/-! ## The certificate -/
/-- Not empty, not at distance 0 (there stands the head of the file), it ends at or below 2^54, its parts lie inside it in order, and none has a range of permitted values:
a condition on what a variable contains stands in `allowed`, where the message repeats it. -/
def Variable.fine (v : Variable) : Bool := decide (v.at_ ≠ 0) && decide (0 < v.size) && decide (v.at_ + v.size ≤ 2^54) &&
  !v.parts.isEmpty && partsSound v.size 0 v.parts && v.parts.all (·.valid.isEmpty)
def Variable.apart (v : Variable) (at_ size : Nat) : Bool := decide (v.at_ + v.size ≤ at_) || decide (at_ + size ≤ v.at_)
/-- No two variables share a byte, and none shares one with a table: the claim would then not be about every content. -/
def variablesSound (data : List Constant) (vs : List Variable) : Bool :=
  vs.all Variable.fine && pairwise (fun v w => v.apart w.at_ w.size) vs && vs.all fun v => data.all fun c => v.apart c.at_ c.bytes.length
/-- No variable shares a byte with one of these codes. -/
def VariablesOutside (base : BitVec 64) (vs : List Variable) (fs : List Code) : Prop := ∀ v ∈ vs, ∀ f ∈ fs,
  (v.start base).toNat + v.size ≤ (Layout.pc f.pc f.text 0).toNat ∨ (Layout.pc f.pc f.text 0).toNat + 4 * f.text.count ≤ (v.start base).toNat

/-- `SatisfiableWith` without assumed functions, and in the SAME call the variables are there. In the last `ApartAll` each variable counts as written, so in this call no argument
points into one. It says that ONE content is covered. That others are, too, nobody has shown; look at `allowed`. -/
def SatisfiableVars (signs : Bool) (base : BitVec 64) (data : List Constant) (vars : List Variable) (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg)
    (inputs : List RegBits) (meet : List (Nat × Nat × Meet)) (allowed : Args → Ins blocks → Rows arrays → Before vars → Prop)
    (stack : Args → Ins blocks → Rows arrays → Before vars → Nat) (maxStack : Nat) : Prop :=
  ∃ (plan : AccessPlan) (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays) (zs : Before vars),
    let n := stack (argsOf s) xs ys zs
    let given := areas s blocks xs ++ arrayAreas s arrays ys
    Loaded plan E (f :: reaches) ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc f.pc f.text 0) s ∧ E.ret.toNat < 2^55 ∧
    s.regs.gpr[30] = E.ret ∧ (signs = true → CanSign s) ∧ FileData s base data ∧ (∀ w ∈ inputs, w.ok s.regs.gpr) ∧ All E s blocks xs ∧ Supply E s arrays ys ∧
    VariablesGiven base E s vars zs ∧ allowed (argsOf s) xs ys zs ∧
    s.regs.SP_EL0.toNat % 16 = 0 ∧ (n ≠ 0 → StackGiven n E s) ∧ n = maxStack ∧ (∀ a ∈ given, 0 < a.size) ∧
    ApartAll meet (⟨true, below s n, n⟩ :: (given ++ constantAreas base data ++ variableAreas base vars)) ∧
    ApartAll (oneRoot blocks arrays) (⟨true, below s n, n⟩ :: (given.map (fun a => { a with written := true }) ++ constantAreas base data ++
      (variableAreas base vars).map fun a => { a with written := true })) ∧
    Ordinary blocks arrays s xs ys

/-- `CertifiedWith` for `WorksVars`. The fields without a comment are those of `Certified` and `CertifiedWith`. There is no field `named`: the model doesn't get the state. It is
another type: nothing that asks for `Certified` or `CertifiedWith` accepts it. -/
structure CertifiedVars (signs : Bool) (base : BitVec 64) (data : List Constant) (vars : List Variable) (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg)
    (inputs : List RegBits) (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (anyOf : List (Slice × Ranges)) (shifts : List (Root × Nat × Nat))
    (allowed : Args → Ins blocks → Rows arrays → Before vars → Prop) (stack : Args → Ins blocks → Rows arrays → Before vars → Nat) (maxStack : Nat)
    (steps : Option (Args → Ins blocks → Rows arrays → Before vars → Nat))
    (value : Args → Ins blocks → Rows arrays → Before vars → answer.Value × Outs blocks × Results arrays × After vars) : Prop where
  sound : Works.headerSound blocks arrays inputs meet kept answer results maxStack = true
  placed : Placed base
  constantsSound : Memory.constantsSound data = true
  variablesSound : Memory.variablesSound data vars = true
  outsideCode : OutsideCode base data (f :: reaches)
  /-- Otherwise the claim would not be about every content: the bytes of the code are known. -/
  variablesOutside : VariablesOutside base vars (f :: reaches)
  aligned : (alignedFor arrays f && reaches.all Code.aligned) = true
  dataAligned : ((data.isEmpty && vars.isEmpty) || !arrays.any ArrayArg.anyAddress) = true
  bounded : ∀ (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays) (zs : Before vars), (∀ w ∈ inputs, w.ok s.regs.gpr) → All E s blocks xs →
    Supply E s arrays ys → VariablesGiven base E s vars zs → allowed (argsOf s) xs ys zs → stack (argsOf s) xs ys zs ≤ maxStack ∧ stack (argsOf s) xs ys zs % 16 = 0
  told : answer.untold = anyOf
  shiftsTold : shifted blocks arrays = shifts
  satisfiable : SatisfiableVars signs base data vars f reaches blocks arrays inputs meet allowed stack maxStack
  works : WorksVars signs base data vars f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
