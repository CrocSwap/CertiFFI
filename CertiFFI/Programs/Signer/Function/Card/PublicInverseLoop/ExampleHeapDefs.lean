/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleDefs
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.HeapInputs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit false

def reading : ByteMap := fun x => byte x.toNat

def ctor : ScalarCtor (Fin 32 → BitVec 8) where
  request := ⟨⟨40, 8, by decide, by decide⟩, 40, 5, by decide, by decide⟩
  tag := 0
  ctorTag := by decide
  payload bytes val := bytes = val
  functional _ _ _ first second := first.symm.trans second

def objectAt (id : Nat) (a : BitVec 64) (persistent : Bool) : Cell (Fin 32 → BitVec 8) :=
  let payload := fun i : Fin 32 => reading (a + BitVec.ofNat 64 (8 + i.val))
  ⟨id, if persistent then none else some 0, a, ctor,
    if persistent then .persistent payload else .live payload⟩

def objects := [
  objectAt 0 0x10000 false, objectAt 1 0x10040 false, objectAt 2 0x10080 false,
  objectAt 3 (BitVec.ofNat 64 x5Off) true, objectAt 4 (BitVec.ofNat 64 x6Off) true]

def root (r : Fin 31) (id : Nat) (mode : RootMode) : Root :=
  ⟨r.val, .register r, .object id, mode⟩

def retained := [root 19 0 .owned, root 21 1 .owned, root 22 2 .owned]

def incoming := [root 1 0 .borrowed, root 2 1 .borrowed, root 3 2 .owned,
  root 4 0 .owned, root 5 3 .owned, root 6 4 .owned] ++ retained

def page : Page :=
  ⟨0, 0x10100, 32, 40, 8, 5, [0x10000, 0x10040, 0x10080], [], []⟩

/-- Logical permissions in Rep cover object bytes, including persistent objects.
They do not imply EL0 write permission. -/
def tracked (x : BitVec 64) : Prop :=
  InRegion 0x10000 4096 x ∨ InRegion (BitVec.ofNat 64 x6Off) 80 x

def heap : Heap (Fin 32 → BitVec 8) where
  permissions := ⟨tracked, tracked⟩
  cells := objects
  roots := incoming
  pages := [page]
  privateRegions := [⟨0, .allocator 0, page.metadata⟩]
  nextObject := 5
  nextRoot := 31
  nextPage := 1
  nextPrivate := 1

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
