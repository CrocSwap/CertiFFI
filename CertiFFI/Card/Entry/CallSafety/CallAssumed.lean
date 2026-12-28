/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.AssumedConsistent
public import CertiFFI.Card.Entry.CallSafety.LibraryByHand
public import CertiFFI.Card.Entry.CallSafety.JointPathBlocks

/-! The caller's step over the BL to an ASSUMED function. What the caller shows is the same as for a callee with a proof
(`PathCall.Supplied`), and what it gets back is nearly the same (`PathCall.Left`): not x30, for the assumption does not speak of it. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false

/-- What an assumed function leaves, seen by the caller; `w` is the caller's next snapshot. The names are those of `PathCall.Left`. -/
structure LeftAssumed (a : Assumed) (v : State) (out w : StateSnap) (xs : Ins a.blocks) (ys : Rows a.arrays) : Prop where
  sp : w.sp = out.sp
  result : a.answer.Holds v w.g (a.value v xs ys).1 (lengths a.arrays ys)
  saved : ∀ j (hj : j < 31), 19 ≤ j → j ≠ 30 → w.g[j] = out.g[j]
  others : ∀ q, (∀ c ∈ PathCall.calleeAreas a.blocks a.arrays a.room v xs ys, c.written = true → ¬ bytes c.start c.size q) → w.V q = out.V q
  written : ∃ V : Bytes, (∀ q, Untagged q → w.V q = V q) ∧ BlocksAfter v V a.blocks xs (a.value v xs ys).2.1 ∧ ArraysAfter v V a.arrays ys (a.value v xs ys).2.2

theorem Reached.assumed {a : Assumed} (sound : a.sound = true) {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {library : List (BitVec 64)}
    {base pc : BitVec 64} {s : State} {out : StateSnap} (good : E.Safe) (det : CodeDet E.code) (assume : a.Holds base E s)
    (listed : pc ∈ a.sites.map fun d => base + BitVec.ofNat 64 d) (site : Library.Site plan E library s pc (a.start base) a.room out)
    (xs : Ins a.blocks) (ys : Rows a.arrays)
    (given : ∀ v, PathCall.Entry E (a.start base) pc s out v → PathCall.Supplied a.blocks a.arrays a.inputs [] a.allowed (fun _ _ _ => a.room) E v xs ys)
    (here : Library.Reached plan E scope library s pc out) :
    ∃ v w, PathCall.Entry E (a.start base) pc s out v ∧ LeftAssumed a v out w xs ys ∧ Library.Reached plan E scope library s (pc + 4#64) w := by
  obtain ⟨shape, rows, _⟩ := Assumed.shape sound
  obtain ⟨v, d, w, enter, gives, regs, mem, behind, there⟩ := Library.Reached.call good det assume listed site (fun v e =>
    have h := given v e
    ⟨h.numbers, xs, ys, h.structs, h.rows, h.permitted, h.apart⟩) here
  have h := given v enter
  obtain ⟨result, blocks, arrays⟩ := gives E xs ys h.structs h.rows h.permitted
  refine ⟨v, w, enter, ⟨behind.sp, regs ▸ result, behind.saved, fun q far => behind.same q ?_ ?_, memory d, mem, blocks, arrays⟩, there⟩
  · rintro ⟨E', xs', ys', c, r, _, area, m, wr, hq⟩
    obtain rfl := ins_one a.blocks (fun b m => (shape b m).2.2) h.structs c
    obtain rfl := rows_one a.arrays rows h.rows r
    exact far area (List.mem_cons_of_mem _ m) wr hq
  · intro lent
    exact far _ List.mem_cons_self rfl ((Library.lent_stack enter q).2 lent)
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
