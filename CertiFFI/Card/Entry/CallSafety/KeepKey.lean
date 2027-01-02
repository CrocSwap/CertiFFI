/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.CallJoint
import CertiFFI.Card.Entry.CallSafety.SignedCall

/-! For a caller that signs its return address: `callJoint`, and the signing key behind the call is that of the start. As `callWorksKeepKey`: nobody assumes that the called function keeps the key.
Its claim is taken at the plan of its own code, and `allKeysOk` looks at each of its instructions. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SignedCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open CertiFFI.Card.Entry.CallSafety.Claim (Code Loaded only)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory (allFit loaded_own_all)
open CertiFFI.Card.Entry.CallSafety.Claim.Joint (Header End Own Hidden Models WorksJoint)
open CertiFFI.Card.Entry.CallSafety.PathCall (Entry Alone Learned)
set_option autoImplicit false

/-- Without an allocator the premises of a call don't look at the plan. -/
theorem premises_plan {H : Header} (alone : Alone H) {models : Models H.assumed} {at_ : BitVec 64} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {plan plan' : AccessPlan} {E : Env} {v : State}
    {own : Own} {h : Hidden H.guard} {m : H.Held} {bs : List (BitVec 64 × Nat)} (p : H.Premises models at_ allowed stack plan E v own h m bs) : H.Premises models at_ allowed stack plan' E v own h m bs := by
  have quiet : H.allocates = false := by simp [Header.allocates, alone.assumed]
  obtain ⟨a, b, c, d, e, f, g, i, j, -, l⟩ := p
  exact ⟨a, b, c, d, e, f, g, i, j, (fun yes => absurd (quiet.symm.trans yes) (by decide)), l⟩

/-- `given` may use that the key is still the one of the start: a called function that signs asks for `CanSign`. -/
theorem callJointKeepKey {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {base at_ : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat} {s u : State} {out : StateSnap}
    {H : Header} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {steps : Option (H.Seen → H.Held → Nat)} {value : H.Seen → H.Held → End H → Prop}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (H.code at_ :: H.reaches at_)) (live : 0 < (H.code at_).text.count)
    (ok : Layout.callOK base t i ((H.code at_).pc + (H.code at_).text.entry) = true)
    (back : ∀ c ∈ H.code at_ :: H.reaches at_, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (H.code at_ :: H.reaches at_) = true) (keys : allKeysOk (H.code at_ :: H.reaches at_) = true)
    (blKey : Pac.KeyOk (t.words i)) (sign : Pac.Signing (seeReset s).regs)
    (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (alone : Alone H) (cert : WorksJoint H models at_ allowed stack steps value)
    (own : Own) (h : Hidden H.guard) (m : H.Held)
    (given : ∀ v, Entry E (Layout.pc (H.code at_).pc (H.code at_).text 0) (Layout.pc base t i) s out v → Pac.SameKey s v →
      H.Premises models at_ allowed stack plan (only E (H.code at_ :: H.reaches at_) (Layout.pc base t i + 4#64)) v own h m [])
    (inside : ∀ v, Entry E (Layout.pc (H.code at_).pc (H.code at_).text 0) (Layout.pc base t i) s out v →
      ∀ q, Claim.Memory.InAreas (H.allAreas at_ v h (stack (H.seen v) m) m ++ H.errnoArea own) q → scope q) :
    ∃ v d n, Entry E (Layout.pc (H.code at_).pc (H.code at_).text 0) (Layout.pc base t i) s out v ∧ Pac.SameKey s v ∧
      (∀ k, steps.map (fun f => f (H.seen v) m) = some k → n = k) ∧ Learned H at_ stack value own h m v d ∧
      Run E (n + 1) u d ∧ Recorded plan E scope (n + 1) u d ∧ At E (Layout.pc base t i + 4#64) d ∧ Pac.SameKey s d := by
  have hi : i < t.count := by
    simp only [Layout.callOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    omega
  obtain ⟨row, w, resume⟩ := Layout.checkedCall caller (Claim.loaded_mem _ loaded _ (List.mem_cons_self ..)) good ok live
  obtain ⟨v, ent⟩ := Return.enter (scope := scope) good det row (Return.Prefix.start cursor ⟨.refl _, snap.2⟩)
  have first : (H.code at_).pc + (H.code at_).text.entry = Layout.pc (H.code at_).pc (H.code at_).text 0 := by simp [Layout.pc]
  have enter : Entry E (Layout.pc (H.code at_).pc (H.code at_).text 0) (Layout.pc base t i) s out v := by
    rw [← first]
    have e := PathCall.Entry.ofEntered ent
    exact ⟨⟨e.regs.cursor, snap.1.trans e.regs.walks, e.regs.sp, e.regs.link, e.regs.regs⟩, snap.1.trans e.snap.1, e.snap.2⟩
  have keyV : Pac.SameKey s v := key.step sign (caller.code i hi) blKey cursor ent.run
  have signV : Pac.Signing (seeReset v).regs := sameKey_signing keyV sign
  have placed := loaded_own_all (H.code at_ :: H.reaches at_) fits plan E loaded
  have keyRows : ∀ q op d, Claim.planOf (H.code at_ :: H.reaches at_) q = some (op, d) → Pac.KeyOk op.encode := planOf_keys keys
  have quiet : H.allocates = false := by simp [Header.allocates, alone.assumed]
  have none' : ∀ bs, H.handed bs = [] := fun bs => by simp [Header.handed, quiet]
  have ends := cert.2 (Claim.planOf (H.code at_ :: H.reaches at_)) (only E (H.code at_ :: H.reaches at_) (Layout.pc base t i + 4#64)) v
    (Claim.only_loaded placed) (only_safe_signed good back) (Claim.only_det det) (Claim.only_at live enter.regs.cursor) own h m
    (by rw [none']; exact premises_plan alone (given v enter keyV))
  have wide : ∀ q, H.scopeAll (H.allAreas at_ v h (stack (H.seen v) m) m ++ H.errnoArea own) [] [] q → scope q := fun q hq =>
    inside v enter q (by simpa only [Header.scopeAll, Header.scope, show H.lends = false by simp [Header.lends, alone.assumed], quiet] using hq)
  have done : ∃ n, (∀ k, steps.map (fun f => f (H.seen v) m) = some k → n = k) ∧
      Claim.Returns (Claim.planOf (H.code at_ :: H.reaches at_)) (only E (H.code at_ :: H.reaches at_) (Layout.pc base t i + 4#64)) v scope n
        fun z => Learned H at_ stack value own h m v z ∧ Pac.SameKey v z := by
    have low : (Layout.pc base t i + 4#64).toNat < 2^55 := by have := good.low _ _ resume; omega
    cases steps with
    | some k =>
      simp only [none', Header.fars, quiet, alone.assumed, alone.exits, alone.lands, alone.noVectors, Header.inPieces, alone.noThread, Bool.or_false, List.map_nil, List.isEmpty_nil, Bool.not_true, Option.map_some, Claim.Joint.Ends] at ends
      obtain ⟨d, ran, log, stop, -, e, val, holds⟩ := ends low enter.regs.link
      exact ⟨_, fun _ e => Option.some.inj e, fun _ _ => ⟨d, ran, log.widen wide, stop, ⟨e, val, holds.2⟩, (Pac.SameKey.refl v).recorded signV keyRows ran log⟩⟩
    | none =>
      simp only [none', Header.fars, quiet, alone.assumed, alone.exits, alone.lands, alone.noVectors, Header.inPieces, alone.noThread, Bool.or_false, List.map_nil, List.isEmpty_nil, Bool.not_true, Option.map_none, Claim.Joint.Ends] at ends
      obtain ⟨n, d, ran, log, stop, -, e, val, holds⟩ := ends low enter.regs.link
      exact ⟨n, fun _ e => (nomatch e), fun _ _ => ⟨d, ran, log.widen wide, stop, ⟨e, val, holds.2⟩, (Pac.SameKey.refl v).recorded signV keyRows ran log⟩⟩
  obtain ⟨n, count, claim⟩ := done
  obtain ⟨d, body, atNext, ⟨learned, keyVD⟩, log⟩ := comesBackSigned good det placed live back keyRows signV resume enter.regs.cursor enter.regs.link claim
  refine ⟨v, d, n, enter, keyV, count, learned, ?_, ?_, atNext, sameKey_trans keyV keyVD⟩
  · rw [Nat.add_comm n 1]
    exact ent.run.append body
  · rw [Nat.add_comm n 1]
    exact ent.log.append (recorded_ofPlan (planOf_sub loaded) log)

end CertiFFI.Card.Entry.CallSafety.SignedCall
end
