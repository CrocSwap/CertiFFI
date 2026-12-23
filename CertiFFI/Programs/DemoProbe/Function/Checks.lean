/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.DemoProbe.Function.Near.Gen.EntryRecordedRegion
public import CertiFFI.Programs.DemoProbe.Function.Near.Gen.Leaf
public import CertiFFI.Programs.DemoProbe.Function.Far.Gen.EntryRecordedRegion
public import CertiFFI.Programs.DemoProbe.Function.Far.Gen.Leaf
public import CertiFFI.Programs.DemoProbe.Function.Clobber.Gen.EntryRecordedRegion
public import CertiFFI.Programs.DemoProbe.Function.Clobber.Gen.Leaf

/-! Static placement and counted composition for the two-trip example.
The loop edges below are obligations for a machine execution proof. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.DemoProbe.Function
open CertiFFI.Card.Walk.Listing IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure Layout where
  caller : Text
  leaf : Text
  dataAddr : BitVec 64

def near : Layout := ⟨Near.Gen.Entry.listing, Near.Gen.Leaf.listing, 0x2008⟩
def far : Layout := ⟨Far.Gen.Entry.listing, Far.Gen.Leaf.listing, 0x4008⟩
def clobber : Layout := ⟨Clobber.Gen.Entry.listing, Clobber.Gen.Leaf.listing, 0x2008⟩

def Layout.wordsOK (l : Layout) : Bool :=
  (List.range l.caller.count).all l.caller.check &&
  (List.range l.leaf.count).all l.leaf.check

/-- Require the actual saved pair, counter initialization, increment,
decrement, B.NE to word 2, restore and return. Only the BL varies. -/
def Layout.callOK (l : Layout) : Bool :=
  let c := l.caller
  c.count == 8 && c.entry == 0x1000 &&
  c.words 0 == 0xa9bf7bfd && c.words 1 == 0xd2800042 &&
  c.words 2 == 0x91000400 && c.words 4 == 0xf1000442 &&
  c.words 5 == 0x54ffffa1 && c.words 6 == 0xa8c17bfd &&
  c.words 7 == 0xd65f03c0 &&
  decide ((c.op 3).destinations (c.addr 3) = .call l.leaf.entry (c.addr 4)) &&
  decide ((c.op 5).destinations (c.addr 5) = .branch (c.addr 2) (c.addr 6))

/-- Evaluate the page displacement at the leaf PC, then the unshifted ADD.
Keep destination registers separate so a valid address cannot hide a clobber. -/
def Layout.pairOK (l : Layout) : Bool :=
  let t := l.leaf
  t.count == 3 && t.words 2 == 0xd65f03c0 &&
  match t.op 0, t.op 1 with
  | .adrp p, .addImm a =>
    let page := (t.entry &&& 0xfffffffffffff000#64) +
      AddressRelative.displacement true (AddressRelative.Adrp.operands p)
    p.Rd != 31 && a.Rn == p.Rd && a.sf == 1 && a.sh == 0 &&
      page + AddSubImm.immOf a.imm12 a.sh == l.dataAddr
  | _, _ => false

def Layout.keepsCounter (l : Layout) : Bool :=
  match l.leaf.op 0, l.leaf.op 1, l.leaf.op 2 with
  | .adrp p, .addImm a, .ret _ => p.Rd != 2 && a.Rd != 2
  | _, _, _ => false

def Layout.path (l : Layout) : List Site :=
  let c := fun i => Site.mk l.caller i
  let f := fun i => Site.mk l.leaf i
  let body := [c 2, c 3, f 0, f 1, f 2, c 4, c 5]
  [c 0, c 1] ++ body ++ body ++ [c 6, c 7]

def Layout.placed (l : Layout) : Bool :=
  l.wordsOK && l.callOK && l.pairOK && nestedPath [] l.path &&
  l.path.length == 18 && (l.path.filter fun s => s.pc == l.leaf.entry).length == 2

def Layout.accept (l : Layout) := l.placed && l.keepsCounter

theorem near_ok : near.accept = true := by decide +kernel
theorem far_ok : far.accept = true := by decide +kernel
theorem relocated : near.caller.words 3 ≠ far.caller.words 3 ∧
    near.leaf.words 0 ≠ far.leaf.words 0 ∧ near.leaf.entry.toNat / 4096 ≠
      far.leaf.entry.toNat / 4096 := by decide +kernel

theorem clobber_rejected : clobber.placed = true ∧ clobber.keepsCounter = false ∧
    clobber.accept = false := by decide +kernel

open CertiFFI.Card.Entry CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Instantiate the generated region with two visits and charge the final RET.
Each seven-step body includes BL and the three-step leaf through its own RET. -/
def Counted (pc : Nat → BitVec 64) : Prop :=
  ∀ (E : Env) (plan : AccessPlan) (scope : BitVec 64 → Prop) (dst : BitVec 64)
    (pre exit tail post : State → Prop) (inv : Nat → State → Prop),
    RecordedContractN plan E scope 2 (pc 0) (pc 2) pre (inv 1) →
    (∀ k, k < 1 → RecordedContractN plan E scope 7 (pc 2) (pc 2) (inv (k+1)) (inv k)) →
    RecordedContractN plan E scope 7 (pc 2) (pc 6) (inv 0) exit →
    RecordedContractN plan E scope 1 (pc 6) (pc 7) exit tail →
    RecordedContractN plan E scope 1 (pc 7) dst tail post →
    RecordedContractN plan E scope 18 (pc 0) dst pre post

theorem near_counted : Counted (Near.Gen.EntryRecordedRegion.pcAt 0) := by
  intro E plan scope dst pre exit tail post inv front back last pop ret
  exact (Near.Gen.EntryRecordedRegion.region_contract E 0 1 pre tail exit inv
    front back last pop).seq ret

theorem far_counted : Counted (Far.Gen.EntryRecordedRegion.pcAt 0) := by
  intro E plan scope dst pre exit tail post inv front back last pop ret
  exact (Far.Gen.EntryRecordedRegion.region_contract E 0 1 pre tail exit inv
    front back last pop).seq ret

end CertiFFI.Programs.DemoProbe.Function
end
