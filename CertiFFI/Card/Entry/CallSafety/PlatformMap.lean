/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformPage
public import CertiFFI.Card.Bridge.Release.Instruction.Translation.TreeDisjoint

/-! Allocate only the intermediate tables and leaf pages needed by a
sparse set of absolute addresses. The proposed mapping is untrusted.
PlatformTree checks its descriptors and PlatformEntry checks every walk. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
set_option autoImplicit false

structure Mapping where
  tabs : List (Nat × Nat)
  slots : List (Nat × BitVec 64)
  pages : List Nat
  prefixes : List Nat

/-- A node is a translation level and a virtual page prefix. Each prefix
gets one physical frame, including the root at address zero. -/
def mappingFor (sites : List Nat) (data : Nat) (writable : List Nat) : Mapping :=
  let pages := (((data :: sites).map (· / 4096)) ++ writable).eraseDups
  let layer := fun l : Nat =>
    (pages.map fun p => (l, p / 512^(4-l))).eraseDups
  let tables := [(0,0)] ++ layer 1 ++ layer 2 ++ layer 3
  let nodes := tables ++ layer 4
  let base := fun p => 4096 * nodes.idxOf p
  let desc := fun (p : Nat × Nat) =>
    (base (p.1-1, p.2/512) + (p.2%512)*8,
      BitVec.ofNat 64 (base p + if p.1 = 4 then (if p.2 ∈ writable then 0x743 else 0x7c3) else 3))
  ⟨tables.map (fun p => (p.1,base p)), nodes.tail.map desc, pages, nodes.map Prod.snd⟩

def mapping (sites : List Nat) (data : Nat) := mappingFor sites data []

namespace Mapping
variable (m : Mapping)

def cut : Nat := 4096 * m.tabs.length
def stop : Nat := m.cut + 4096 * m.pages.length
def leaves : List Nat := (List.range m.pages.length).map (fun j => m.cut + 4096*j)
def keys : List Nat := m.slots.map Prod.fst

def tableByte (x : Nat) : BitVec 8 :=
  let pos := x / 8 * 8
  if pos ∈ m.keys then
    let word := ((m.slots.lookup pos).getD 0)
    word.extractLsb' (8 * (x%8)) 8
  else 0

def source (x : Nat) : Nat :=
  (m.pages[(x-m.cut)/4096]?.getD 0) * 4096 + x%4096

def byte (page : Nat → BitVec 8) (x : Nat) : BitVec 8 :=
  if x < m.cut then m.tableByte x else page (m.source x)

end Mapping

variable [d : SynCore.Input]

/-- Keep the original chip, register initialization and entry PC. Only
RAM changes. Its size depends on the number of pages, not the highest VA. -/
def state (m : Mapping) (entry : BitVec 64) : State :=
  { SynCore.Placed.state entry with
    mem := (List.range m.stop).foldl (fun a j => a.insert j (m.byte d.pageByte j)) ∅ }

namespace Mapping
variable (m : Mapping) (entry : BitVec 64)

private theorem lookupAux (x : Nat) (l : List Nat) (a : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun t j => t.insert j (m.byte d.pageByte j)) a).get? x =
      if x ∈ l then some (m.byte d.pageByte x) else a.get? x := by
  revert a
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : b = x
    · subst b; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup {x : Nat} (hx : x < m.stop) :
    (state m entry).mem.get? x = some (m.byte d.pageByte x) := by
  unfold state
  dsimp only
  rw [lookupAux, ite_eq_left (List.mem_range.mpr hx)]

theorem tableMem {x : Nat} (hx : x < m.cut) :
    memOf (state m entry) x = m.tableByte x := by
  change (state m entry).mem.getD x 0 = _
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
    lookup m entry (show x < m.stop by unfold stop; omega)]
  exact ite_eq_left hx

end Mapping
end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
