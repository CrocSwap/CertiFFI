/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.VectorSignedReturn

/-! Calling a function with `WorksVectorSigned` -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open OSWitness.Linux (LinuxK)
open Claim (Code Loaded only)
open Claim.Memory
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {base target pc : BitVec 64}
  {t : Listing.Text} {width : Nat → Nat} {i : Nat} {f : Code} {reaches : List Code}
  {s u v : State} {out : Simd.Snap}

open SignedCall
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

/-- The caller gets the callee's result, vector frame, access log, and
    signing invariant. Check the words of the BL and of the entire callee. -/
theorem callWorksVectorSignedKeepKey {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)}
    {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {steps : Option (State → Ins blocks → Rows arrays → Nat)}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count) (hi : i < t.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (keeps : (IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (t.words i) && IsaWitness.Std.Simd.checkControls (t.words i)) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : VectorKeys.allCodes (f :: reaches) = true)
    (bl : VectorKeys.check (t.words i) = true)
    (sign : Pac.Signing (seeReset s).regs) (key : Pac.SameKey s u)
    (cursor : At E (Layout.pc base t i) u) (snap : Simd.atSnap s out u)
    (cert : WorksVectorSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (saves : kept ≤ 30) (xs : Ins blocks) (ys : Rows arrays)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out.core v →
      Supplied blocks arrays inputs meet allowed stack (only E (f :: reaches) (Layout.pc base t i + 4#64)) v xs ys)
    (inside : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out.core v →
      ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys) q → scope q) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out.core v ∧ Pac.SameKey s v ∧
      (∀ m, steps.map (fun k => k v xs ys) = some m → n = m) ∧
      SimdRecord.Log plan E scope (n + 1) u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Simd.Frame out.v (IsaWitness.Std.Simd.bank d) ∧ IsaWitness.Std.Simd.Enabled d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out.core w xs ys (value v xs ys) := by
  obtain ⟨kernel⟩ : Nonempty LinuxK := ⟨OSWitness.Standard.v1QuietK 0 0⟩
  obtain ⟨row, w, resume⟩ := Layout.checkedCall caller (Claim.loaded_mem _ loaded f (List.mem_cons_self ..)) good ok live
  have here : atSnap u out.core u := ⟨.refl _, snap.1.2⟩
  obtain ⟨v, ent⟩ := Return.enter (scope := scope) good det row (Return.Prefix.start cursor here)
  have first : f.pc + f.text.entry = Layout.pc f.pc f.text 0 := by simp [Layout.pc]
  have enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out.core v := by
    rw [← first]
    exact (Entry.ofEntered ent).since snap.1.1
  simp only [Bool.and_eq_true] at keeps
  have after := SimdRecord.scalarSnap kernel det (caller.code i hi) (Or.inl ⟨keeps.1, IsaWitness.Std.Simd.keeps_of_check keeps.2⟩) cursor ent.run snap enter.snap
  have keyV : Pac.SameKey s v := key.step sign (caller.code i hi) (VectorKeys.sound bl) cursor ent.run
  have signV : Pac.Signing (seeReset v).regs := sameKey_signing keyV sign
  let calleePlan : AccessPlan := Claim.planOf (f :: reaches)
  let E' : Env := only E (f :: reaches) (Layout.pc base t i + 4#64)
  have ownLoadedE : Loaded calleePlan E (f :: reaches) :=
    loaded_own_all (f :: reaches) fits plan E loaded
  have ownLoaded : Loaded calleePlan E' (f :: reaches) := Claim.only_loaded ownLoadedE
  have subPlan : ∀ q op d, calleePlan q = some (op, d) → plan q = some (op, d) :=
    planOf_sub loaded
  have keyRows : ∀ q op d, calleePlan q = some (op, d) → Pac.KeyOk op.encode :=
    planOf_keys (VectorKeys.toScalar keys)
  have can : Claim.CanSign v := ⟨signV, fun j hj => by
    rw [enter.regs.link]
    exact code_below_topBit cursor good resume j (sameKey_topBit key ▸ sameKey_topBit keyV ▸ hj)⟩
  have sup := given v enter
  have inst := cert calleePlan E' v ownLoaded (only_safe_signed good back) (Claim.only_det det)
    (Claim.only_at live enter.regs.cursor) can sup.numbers xs sup.structs ys sup.rows sup.permitted sup.lent sup.apart
  obtain ⟨n, d, count, log, atNext, frame, still, keyVD, done⟩ :=
    comesBackVectorSigned good det ownLoadedE live back keyRows signV resume
      enter.regs.cursor enter.regs.link after.2.2 inst
  obtain ⟨w', finalSnap, left⟩ := Left.ofEnd enter rfl saves done
  have wide := log.widen (inside v enter)
  have callerLog : SimdRecord.Log plan E scope n v d := by
    refine ⟨wide.run, fun main k => ?_⟩
    obtain ⟨xs', ks, os, path, len, each⟩ := wide.visits main k
    refine ⟨xs', ks, os, path, len, fun p mem => ?_⟩
    obtain ⟨win, walk, op, al, hp, retired⟩ := each p mem
    exact ⟨win, walk, op, al, subPlan _ _ _ hp, retired⟩
  refine ⟨v, d, w', n, enter, keyV, count, ?_, atNext, finalSnap, sameKey_trans keyV keyVD, ?_, still, left⟩
  · rw [Nat.add_comm n 1]
    exact (SimdRecord.Log.ofScalar ent.run ent.log).append callerLog
  · rw [← after.2.1]
    exact frame

end CertiFFI.Card.Entry.CallSafety.PathCall
end
