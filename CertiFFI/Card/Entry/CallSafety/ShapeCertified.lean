/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ShapeWorks
/-! The certificate form for `Shaped`. `Shaped` alone can be true and say nothing: a description that no memory meets, or a condition `allowed`
that no call meets, leaves no case. `ShapeCertified` demands besides that the header check says `true` and that ONE ordinary call meets every
premise, with at least one node of each kind, two nodes in all, every first pointer leading to a node, and two records in a trailing array of each
kind that can have two. Like `Works.Certified` it doesn't say that your usual calls are covered.
`allowed` and the pairs in `twoWays` are in no check: the message has to repeat them. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory

/-- The number of nodes of each kind. -/
def nodeCounts : (ks : List NodeKind) → KindNodes ks → List Nat
  | [], _ => []
  | _ :: ks, n => n.1.length :: nodeCounts ks n.2

/-- Every first pointer leads to a node. Otherwise an `allowed` that says "x1 leads nowhere" would get a certificate, and nobody would learn that the
statement never uses x1. -/
def FirstVals.Lead : (fs : List FirstPtr) → FirstVals fs → Prop
  | [], _ => True
  | _ :: fs, v => v.1.to.isSome = true ∧ FirstVals.Lead fs v.2

/-- The header permits two records or more. -/
def TailSpec.many (t : TailSpec) : Bool :=
  match t.len with
  | .any => true
  | .inField _ _ valid => valid.isEmpty || valid.any fun r => decide (2 ≤ r.2)

/-- Every kind whose trailing array can have two records has a node with at least two: what `Long` is for the arrays of `Works`. -/
def KindNodes.LongTails : (ks : List NodeKind) → KindNodes ks → Prop
  | [], _ => True
  | k :: ks, ns => (k.tail.any TailSpec.many = true → ∃ nd ∈ ns.1, 2 ≤ TailContent.length k.tail nd.tail) ∧ KindNodes.LongTails ks ns.2

/-- A returned node: in a register up to x17, of a kind that is described, at an anchor inside it. -/
def nodeSound (D : ShapeDesc) : Option (Nat × Nat × Nat) → Bool
  | none => true
  | some (r, k, a) => decide (r ≤ 17) && linkTargetSound D.kinds k a 0

/-- The check of the whole header. The part on blocks, inputs, answer and results is the one of `Works`; `shapesSound` refuses a shape without a
first pointer, a kind that nothing reaches, and a place moved by a number from memory. -/
def Shaped.headerSound (blocks : List Block) (D : ShapeDesc) (inputs : List RegBits) (kept : Nat) (answer : Answer)
    (node : Option (Nat × Nat × Nat)) (results : List RegBits) : Bool :=
  Works.headerSound blocks [] inputs [] kept answer results 0 && shapesSound blocks [] inputs [] D && nodeSound D node

/-- ONE start state meets every premise of `Shaped`, with every block there, every kind with a node, two nodes in all, every first pointer leading to a
node, two records where the header permits them, all data apart (also what is only read), at 2^32 or above, and less than 2^32 bytes together. -/
def ShapeSatisfiable (f : Code) (reaches : List Code) (blocks : List Block) (D : ShapeDesc) (inputs : List RegBits)
    (allowed : State → Ins blocks → ShapeContents D → Prop) : Prop :=
  ∃ (plan : AccessPlan) (E : Env) (s : State) (xs : Ins blocks) (c : ShapeContents D) (addrs : AddrTable D.kinds),
    let data := areas s blocks xs ++ shapeAreas D c addrs
    Loaded plan E (f :: reaches) ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc f.pc f.text 0) s ∧ E.ret.toNat < 2^55 ∧
    s.regs.gpr[30] = E.ret ∧ (∀ w ∈ inputs, w.ok s.regs.gpr) ∧ All E s blocks xs ∧ ShapeGivenAt D s c addrs ∧ allowed s xs c ∧
    s.regs.SP_EL0.toNat % 16 = 0 ∧ (∀ a ∈ data, 0 < a.size) ∧ ApartAll [] (data.map fun a => { a with written := true }) ∧
    (∀ a ∈ data, 2^32 ≤ a.start.toNat) ∧ (data.map (·.size)).sum < 2^32 ∧
    (∀ n ∈ nodeCounts D.kinds c.nodes, 0 < n) ∧ 2 ≤ (nodeCounts D.kinds c.nodes).sum ∧
    FirstVals.Lead D.firsts c.firsts ∧ KindNodes.LongTails D.kinds c.nodes

/-- Everything that must be proved about one function with a shape. The fields are those of `Works.Certified`, without stack and arrays, which
`Shaped` doesn't have. -/
structure ShapeCertified (f : Code) (reaches : List Code) (blocks : List Block) (D : ShapeDesc) (inputs : List RegBits)
    (free18 : Bool) (kept : Nat) (answer : Answer) (node : Option (Nat × Nat × Nat)) (results : List RegBits)
    (anyOf : List (Slice × Ranges)) (shifts : List (Root × Nat × Nat)) (twoWays : List (PointerUse × PointerUse))
    (allowed : State → Ins blocks → ShapeContents D → Prop) (steps : State → Ins blocks → ShapeContents D → Nat)
    (value : State → Ins blocks → ShapeContents D → ShapeResult answer blocks) : Prop where
  sound : Shaped.headerSound blocks D inputs kept answer node results = true
  aligned : (f :: reaches).all Code.aligned = true
  /-- The model, the condition and the number of steps look at x0 to x7, the blocks and the nodes, and at nothing else. -/
  named : ∀ s t : State, (∀ r (h : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) → value s = value t ∧ allowed s = allowed t ∧ steps s = steps t
  /-- As in `Works.Certified`: tags of the answer that are not compared with the model. The message prints each one. -/
  told : answer.untold = anyOf
  /-- As in `Works.Certified`: pointers that are never aligned. The message prints each one. -/
  shiftsTold : shifted blocks [] = shifts
  /-- Two pointers that lead to different kinds, anchors or tag widths: calls in which both lead to one address may be left out. The message prints
  each pair. -/
  twoWaysTold : doubtfulPointers D = twoWays
  satisfiable : ShapeSatisfiable f reaches blocks D inputs allowed
  works : Shaped f reaches blocks D inputs free18 kept answer node results allowed steps value

/-- The header check of `Works` keeps out a block that a number from memory moves, and `noPlus` does so for first pointers. So no accepted header
has one. -/
theorem ShapeCertified.shape {blocks : List Block} {D : ShapeDesc} {inputs : List RegBits} {kept : Nat} {answer : Answer}
    {node : Option (Nat × Nat × Nat)} {results : List RegBits} (h : Shaped.headerSound blocks D inputs kept answer node results = true) :
    shapeSound blocks D = true ∧ kindsOK D = true := by
  simp only [Shaped.headerSound, shapesSound, Bool.and_eq_true] at h
  have s := h.1.2.1
  refine ⟨s, ?_⟩
  simp only [shapeSound, Bool.and_eq_true] at s
  exact s.2

/-- What the certificate adds, 1: the condition holds for at least one call, in which every first pointer leads to a node and the trailing arrays are
long. So `allowed := fun _ _ _ => False` has no certificate, though `Shaped`
is true with it for every function. -/
theorem ShapeCertified.met {f : Code} {reaches : List Code} {blocks : List Block} {D : ShapeDesc} {inputs : List RegBits} {free18 : Bool} {kept : Nat}
    {answer : Answer} {node : Option (Nat × Nat × Nat)} {results : List RegBits} {anyOf : List (Slice × Ranges)} {shifts : List (Root × Nat × Nat)}
    {twoWays : List (PointerUse × PointerUse)} {allowed : State → Ins blocks → ShapeContents D → Prop} {steps : State → Ins blocks → ShapeContents D → Nat}
    {value : State → Ins blocks → ShapeContents D → ShapeResult answer blocks}
    (h : ShapeCertified f reaches blocks D inputs free18 kept answer node results anyOf shifts twoWays allowed steps value) :
    ∃ s xs c addrs, ShapeGivenAt D s c addrs ∧ allowed s xs c ∧ FirstVals.Lead D.firsts c.firsts ∧ KindNodes.LongTails D.kinds c.nodes := by
  obtain ⟨_, _, s, xs, c, addrs, _, _, _, _, _, _, _, _, g, a, _, _, _, _, _, _, _, l, m⟩ := h.satisfiable
  exact ⟨s, xs, c, addrs, g, a, l, m⟩

/-- 2: with a condition that nobody meets `Shaped` alone is true whatever the model says. This is why it is no certificate. -/
theorem shaped_empty (f : Code) (reaches : List Code) (blocks : List Block) (D : ShapeDesc) (inputs : List RegBits) (free18 : Bool) (kept : Nat)
    (answer : Answer) (node : Option (Nat × Nat × Nat)) (results : List RegBits) (steps : State → Ins blocks → ShapeContents D → Nat)
    (value : State → Ins blocks → ShapeContents D → ShapeResult answer blocks) :
    Shaped f reaches blocks D inputs free18 kept answer node results (fun _ _ _ => False) steps value := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ no
  exact no.elim
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
