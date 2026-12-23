/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Example.Bump
public import CertiFFI.Card.Entry.CallSafety.PlatformDefs
public import CertiFFI.Card.Entry.CallSafety.Static

@[expose] public noncomputable section
namespace CertiFFI.Programs.Example.Fixture
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000

def page (words : List (BitVec 32)) (i : Nat) : BitVec 8 :=
  if i = 128 then 7
  else if i < 72 then 0
  else (words[(i-72)/4]?.getD 0).extractLsb' (8*((i-72)%4)) 8

def regs (n : BitVec 64) : Vector (BitVec 64) 31 :=
  (((Vector.replicate 31 0).setIfInBounds 0 128).setIfInBounds 1 n).setIfInBounds 30 0x3000

abbrev scalar : SynCore.Input :=
  ⟨page [0x91000400, 0xd65f03c0], regs 0, 0x100, false⟩

abbrev array (n : BitVec 64) : SynCore.Input :=
  ⟨page [0xaa0003e3, 0xd2800000, 0xb40000a1, 0xf8408462,
         0x8b020000, 0xf1000421, 0x54ffffa1, 0xd65f03c0], regs n, 0x100, false⟩

def scalarPlan : AccessPlan := fun pc =>
  if pc = 0x48 then some (Demo.bump.add, 1)
  else if pc = 0x4c then some (.ret retX30Fields, 1)
  else none

theorem scalarLoaded : Demo.bump.Loaded image scalarPlan (Platform.env scalar 2 0x3000) :=
  ⟨Platform.code scalar _ 0 (by decide), rfl, Platform.code scalar _ 1 (by decide), 1, rfl⟩

theorem scalarStatic : ∀ i < 2, LineCert.WordStatic (Platform.word scalar i) :=
  Static.static_of_symbolStatic (by decide +kernel)

theorem arrayStatic (n : BitVec 64) : ∀ i < 8, LineCert.WordStatic (Platform.word (array n) i) := by
  change ∀ i < 8, LineCert.WordStatic (Platform.word (array 0) i)
  exact Static.static_of_symbolStatic (by decide +kernel)

end CertiFFI.Programs.Example.Fixture
end
