/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.table_get.Call
import CertiFFI.Card.Entry.CallSafety.ShapeCertified

noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt IsaWitness.Std
namespace OpenDoor.table_get
open Example

theorem dataApart : ApartAll [] ((shapeAreas D c ad).map fun a => { a with written := true }) := by
  intro i j hi hj lt
  change j < 3 at hj
  have pair : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inr (.inl (show Versions.Apart 4294967296#64 24 4294967320#64 24 from by intro x hx; bv_omega))
  · exact .inr (.inl (show Versions.Apart 4294967296#64 24 4294967344#64 24 from by intro x hx; bv_omega))
  · exact .inr (.inl (show Versions.Apart 4294967320#64 24 4294967344#64 24 from by intro x hx; bv_omega))

theorem searchNamed {s t : State} (h : ∀ r (h : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) : search s = search t := by
  funext c
  simp only [search, h 1 (by decide), h 2 (by decide)]

/-- x0 describes a table. A slot and an entry's next both describe entries.
The certificate records each mixed pair in both orders. -/
def mixed : List (PointerUse × PointerUse) :=
  let root : PointerUse := ⟨.first 0,0,0,0⟩
  let slot : PointerUse := ⟨.record 0 0,1,0,0⟩
  let next : PointerUse := ⟨.fixed 1 0,1,0,0⟩
  [(root,slot),(root,next),(slot,root),(next,root)]

theorem result : ShapeCertified code [] [] D inputs false 5 (.bits 0 0 64) none [] [] [] mixed
    (fun _ _ c => allowed c) (fun s _ c => (search s c).2) (fun s _ c => ⟨(search s c).1,none,()⟩) where
  sound := by decide +kernel
  aligned := by decide +kernel
  named := fun s t h => by simp only [searchNamed h, and_self]
  told := rfl
  shiftsTold := by decide +kernel
  twoWaysTold := by decide +kernel
  satisfiable := by
    refine ⟨_,machine,start,(),c,ad,Example.loaded,Example.safe,Platform.Linked.det Example.checked,entered,stopLow,link,argsOK,trivial,given,forward,?_,?_,
      dataApart,?_,?_,?_,?_,?_,?_⟩
    · show (0x100000000#64).toNat % 16 = 0
      decide
    · intro a m
      change a ∈ [(⟨false,4294967296#64,24⟩ : Area),⟨false,4294967320#64,24⟩,⟨false,4294967344#64,24⟩] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> decide
    · intro a m
      change a ∈ [(⟨false,4294967296#64,24⟩ : Area),⟨false,4294967320#64,24⟩,⟨false,4294967344#64,24⟩] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> decide
    · show ([24,24,24] : List Nat).sum < 2^32
      decide
    · intro n m
      change n ∈ [1,2] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      omega
    · show 2 ≤ ([1,2] : List Nat).sum
      decide
    · exact ⟨rfl,trivial⟩
    · exact ⟨fun _ => ⟨tab,List.mem_cons_self,Nat.le_refl 2⟩,fun h => Bool.noConfusion h,trivial⟩
  works := table_get

/-- The certificate holds an example call. -/
theorem Example.runs : ShapeCertified code [] [] D inputs false 5 (.bits 0 0 64) none [] [] [] mixed
    (fun _ _ c => allowed c) (fun s _ c => (search s c).2) (fun s _ c => ⟨(search s c).1,none,()⟩) := result
end OpenDoor.table_get
end
