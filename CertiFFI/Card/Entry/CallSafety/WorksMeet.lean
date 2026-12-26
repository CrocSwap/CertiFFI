/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Works

/-! Two or more struct pointers beside a written area: which headers a tool may accept.

`Works` says nothing about a call where a written area overlaps another one undeclared. With two struct pointers this can be hidden: if `c` and `d` may be
equal, then `*c->p` and `*d->p` are one struct in such a call, and if one of them is written, the call is not covered. `easy` accepts only headers where no
permitted equality of two pointers does this. It is no part of `Certified`, and no wrong program can pass because of it: it protects the pass message.
Acceptance builds both questions from the header itself and lets the kernel answer: `easy ... = true` and `doubtful ... = told`.
For headers with at most one struct pointer nothing changes: arrays can still force an overlap there, and only the message line of that pair names it. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory

def Root.isReg : Root → Bool | .reg _ => true | _ => false

/-- No pair in `meet`. Each written area is counted from a register (x0 to x7, or x8) from which nothing else is counted. With a stack, nothing is counted
from SP. Then the pointer of a written area is never one of two pointers that may be equal. -/
def free (blocks : List Block) (arrays : List ArrayArg) (meet : List (Nat × Nat × Meet)) (maxStack : Nat) : Bool :=
  let data := (items maxStack blocks arrays).tail      -- without the stack
  let root (a : Item) : Root := a.place.split.1
  meet.isEmpty && (maxStack == 0 || data.all fun a => root a != Root.sp) &&
    data.all fun a => !a.use.writes || ((root a).isReg && (data.filter fun b => root b == root a).length == 1)

/-- Exactly two structs that may be the same, and nothing else. `sameSound` and `rolesSound` ask this one equality already. -/
def oneSame (blocks : List Block) (arrays : List ArrayArg) (meet : List (Nat × Nat × Meet)) (maxStack : Nat) : Bool :=
  blocks.length == 2 && arrays.isEmpty && maxStack == 0 && meet == [(1, 2, Meet.same)]

/-- The rule of the first version. The first two cases are accepted as before: at most one struct pointer, or nothing written. -/
def easy (blocks : List Block) (arrays : List ArrayArg) (meet : List (Nat × Nat × Meet)) (maxStack : Nat) : Bool :=
  decide ((blocks.map (·.place.split.1)).eraseDups.length < 2) ||
  (maxStack == 0 && (items 0 blocks arrays).tail.all fun a => !a.use.writes) ||
  free blocks arrays meet maxStack || oneSame blocks arrays meet maxStack

/-- Pairs of positions (as in `meet`, the smaller first) with different pointers, both only read or `.any`, that fail the `.same` part of `rolesSound`: as one
struct they would give a number two ranges or two meanings, or need alignments that no address has. The message must say for each pair that
calls with equal pointers may not be covered. -/
def doubtful (blocks : List Block) (arrays : List ArrayArg) (meet : List (Nat × Nat × Meet)) (maxStack : Nat) : List (Nat × Nat) :=
  let all := items maxStack blocks arrays
  (List.range all.length).flatMap fun j => (List.range j).filterMap fun i =>
    match all[i]?, all[j]? with
    | some a, some b =>
        let f := join a.place.split b.place.split
        let asked := a.place.split.1 != b.place.split.1 && ((!a.use.writes && !b.use.writes) || meet.contains (i, j, Meet.any))
        let good := oneMeaning ((memoryRows blocks arrays).map fun r => { r with root := (f (r.root, r.start)).1, start := (f (r.root, r.start)).2 }) &&
          oneRest ((alignments blocks arrays).map fun p => (f p.1, p.2))
        if asked && !good then some (i, j) else none
    | _, _ => none

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
