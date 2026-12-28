/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointJump

/-! A jump (`B`) into a certified function as the LAST step, for a callee with structs AND arrays, some of which may meet.
As `PathCall.jumpWorks`, which is for structs only. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Claim (Code Loaded only)
open Claim.Memory Joint
set_option autoImplicit false
variable {plan : AccessPlan} {E : Env} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
  {f : Code} {reaches : List Code} {s u v : State} {out : StateSnap}

/-- What is given for an environment with fewer codes is given for the whole one: the bytes and their permissions are the same. -/
theorem supply_of_only {fs : List Code} {next : BitVec 64} : (arrays : List ArrayArg) → (ys : Rows arrays) →
    Supply (only E fs next) v arrays ys → Supply E v arrays ys
  | [], _, _ => trivial
  | _ :: arrays, (_, ys), h => ⟨{ h.1 with write := fun w => write_of_only (h.1.write w) }, supply_of_only arrays ys h.2⟩

/-- `B`, callee, and its return, which is ours. `link`: before the jump x30 holds our return address. `Left.sp` then says that the stack pointer at
the end is that before the jump, so the caller must have given its stack back. The bytes below it that the callee may use can have changed
(`Left.others`). `given`: the conditions of the callee hold at ITS first instruction, behind the jump. There is no BL here: `E.ret - 4` only stands in
for its address, so that the callee returns to our caller. -/
theorem jumpWorksAll {scope : BitVec 64 → Prop} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)}
    {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits} {allowed : State → Ins blocks → Rows arrays → Prop}
    {stack : State → Ins blocks → Rows arrays → Nat} {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : KnownCall.tailOK base t i (Layout.pc f.pc f.text 0) = true)
    (cert : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u) (link : out.g[30] = E.ret) (low : E.ret.toNat < 2^55)
    (xs : Ins blocks) (ys : Rows arrays) {fs : List Code} {next : BitVec 64}
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v →
      Supplied blocks arrays inputs meet allowed stack (only E fs next) v xs ys)
    (inside : ∀ v, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v →
      ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys) q → scope q) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v ∧
      (Run E n u d ∧ Recorded plan E scope n u d ∧ d.regs._PC = E.ret) ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (E.ret - 4#64 + 4#64) v (noFlags out) w xs ys (value v xs ys) := by
  obtain ⟨v, one, first, entry, after⟩ :=
    KnownCall.tail (scope := scope) caller (Claim.loaded_mem _ loaded f (List.mem_cons_self ..)) live good det ok cursor snap
  have enter := jumped entry after link
  have h := given v enter
  obtain ⟨m, d, rest, log, stop, done⟩ := cert plan E v loaded good det entry h.numbers xs (all_of_only blocks xs h.structs) ys
    (supply_of_only arrays ys h.rows) h.permitted (fun n => stack_of_only (h.lent n)) h.apart low (enter.regs.link.trans (back4 _))
  obtain ⟨w, seen, left⟩ := Left.ofEnd enter rfl saves done
  exact ⟨v, d, w, _, enter, ⟨one.append rest, first.append (log.widen (inside v enter)), stop⟩, seen, left⟩
end CertiFFI.Card.Entry.CallSafety.PathCall
