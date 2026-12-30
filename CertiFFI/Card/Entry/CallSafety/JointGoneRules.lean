/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.ListClaimRules
/-! Described memory at the end, if blocks of the caller were given back on the way. For structs, arrays and lists alike.
The claim (`Left.HoldsBut`) asks for ONE memory `W` that is the real one outside the blocks that are gone, and in which everything described holds. These rules carry `W` through the function: stores before and after a `free`, and the `free` itself. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Versions
open Classical in
/-- `U` in `area`, `V` elsewhere. -/
def mixed (area : BitVec 64 → Prop) (U V : Walk.Bytes) : Walk.Bytes := fun q => if area q then U q else V q
theorem mixed_in {area : BitVec 64 → Prop} {U V : Walk.Bytes} {q : BitVec 64} (h : area q) : mixed area U V q = U q := ite_eq_left h
theorem mixed_out {area : BitVec 64 → Prop} {U V : Walk.Bytes} {q : BitVec 64} (h : ¬ area q) : mixed area U V q = V q := ite_eq_right h
/-- `P` holds in `V`, but for the blocks that are gone. -/
def But (gone : List (BitVec 64 × Nat)) (P : Walk.Bytes → Prop) (V : Walk.Bytes) : Prop := ∃ W : Walk.Bytes, (∀ q, ¬ InBlocks gone q → W q = V q) ∧ P W
/-- `P` looks only at the bytes of `area`. -/
def Only (area : BitVec 64 → Prop) (P : Walk.Bytes → Prop) : Prop := ∀ W W' : Walk.Bytes, (∀ q, area q → W' q = W q) → P W → P W'
variable {gone gone' : List (BitVec 64 × Nat)} {area touched : BitVec 64 → Prop} {P Q : Walk.Bytes → Prop} {V V' : Walk.Bytes}
theorem But.start (h : P V) : But [] P V := ⟨V, fun _ _ => rfl, h⟩
/-- **A call that takes blocks back.** All described bytes outside the blocks that are gone NOW are as before the call. In the blocks nothing is asked of the memory. -/
theorem But.free (h : But gone P V) (only : Only area P) (more : ∀ q, InBlocks gone q → InBlocks gone' q) (same : ∀ q, area q → ¬ InBlocks gone' q → V' q = V q) : But gone' P V' := by
  obtain ⟨W, eq, holds⟩ := h
  refine ⟨mixed (InBlocks gone') W V', fun q out => mixed_out out, only W _ (fun q mem => ?_) holds⟩
  by_cases inside : InBlocks gone' q
  · exact mixed_in inside
  · rw [mixed_out inside, same q mem inside]; exact (eq q fun x => inside (more q x)).symm
/-- **A store of our own**, before or after such a call, into nothing that is gone. `change`: what the store does to the described contents, in ANY memory that agrees with the real one where it stores. -/
theorem But.store (h : But gone P V) (rest : ∀ q, ¬ touched q → V' q = V q) (alive : ∀ q, touched q → ¬ InBlocks gone q)
    (change : ∀ W W' : Walk.Bytes, (∀ q, touched q → W q = V q) → (∀ q, ¬ touched q → W' q = W q) → (∀ q, touched q → W' q = V' q) → P W → Q W') : But gone Q V' := by
  obtain ⟨W, eq, holds⟩ := h
  refine ⟨mixed touched V' W, fun q out => ?_, change W _ (fun q t => eq q (alive q t)) (fun q t => mixed_out t) (fun q t => mixed_in t) holds⟩
  by_cases t : touched q
  · exact mixed_in t
  · rw [mixed_out t, eq q out, rest q t]
/-- The words of the claim. -/
theorem But.holdsBut {bs : List Block} {as_ : List ArrayArg} {vs : List Variable} {e : Bool} {cs : List CodedArg} {ts : List StructArray} {ls : List ListArg} {base errnoAt : BitVec 64} {s : State} {m : Held bs as_ vs e cs ts ls} {l : Left bs as_ vs e ts ls}
    (h : But gone (fun W => l.Holds base errnoAt s W m) V) : l.HoldsBut base errnoAt s V m gone := by
  obtain ⟨W, eq, holds⟩ := h
  cases gone with
  | nil => have same : W = V := funext fun q => eq q fun ⟨_, mem, _⟩ => nomatch mem
           exact same ▸ holds
  | cons b bs => exact ⟨W, eq, holds⟩
/-- One described block looks only at its own bytes. -/
theorem written_only {s : State} {b : Block} {y : Contents b.parts} (inside : Memory.Inside b.size b.parts) : Only (Claim.bytes (b.base s) b.size) (WrittenBlock s b · y) := fun W W' same h =>
  ⟨Holds.carry (fun i hi => same _ ⟨i, hi, rfl⟩) _ _ inside h.1, h.2.1, fun tight j lt no => (same _ ⟨j, lt, rfl⟩).trans (h.2.2 tight j lt no)⟩
/-- And a list only at the bytes of its nodes. -/
theorem list_only {s : State} {l : ListArg} {n : Nat} {ys : List (Contents l.node.parts)} (inside : Memory.Inside l.node.size l.node.parts) : Only (InAreas (l.areas s n)) (ListAfter l s · n ys) := fun W W' same h =>
  ⟨h.1, fun i hi => written_only (b := l.at i) inside W W' (fun q mem => same q ⟨⟨l.node.use.writes, (l.at i).base s, l.node.size⟩, List.mem_map.mpr ⟨i, List.mem_range.mpr (h.1 ▸ hi), rfl⟩, mem⟩) (h.2 i hi)⟩
/-- The list was changed, then one of its nodes is freed, and everything else in the nodes stays. -/
theorem list_free {s : State} {l : ListArg} {n : Nat} {ys : List (Contents l.node.parts)} (inside : Memory.Inside l.node.size l.node.parts) (block : BitVec 64 × Nat) (h : ListAfter l s V n ys) (same : ∀ q, InAreas (l.areas s n) q → ¬ InBlocks [block] q → V' q = V q) :
    But [block] (ListAfter l s · n ys) V' := (But.start h).free (list_only inside) (fun _ ⟨_, mem, _⟩ => nomatch mem) same
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.But.store
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.But.holdsBut
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.list_free
