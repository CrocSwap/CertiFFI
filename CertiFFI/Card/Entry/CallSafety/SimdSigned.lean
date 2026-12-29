/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunPacVectors
public import CertiFFI.Card.Entry.CallSafety.VectorKeys
public import CertiFFI.Card.Entry.CallSafety.SimdLift
public import OSWitness.Standard.V1CallLinuxDefs

/-! Steps of a function that uses vector registers and signs its return address: the signing key stays the same and vector access stays enabled -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.Walk.Pac (see_get)
open OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open Claim.Memory SignedCall
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def keepsSigned (op : Listing.Op) : Bool :=
  keepsVectors op || (Pac.signWord == op.encode || Pac.checkWord == op.encode)

theorem enabledSignedPath {E : Env} {main : Nat} : ∀ {k l : LinuxK} {s t : State}
    {xs : List RunStep} {ks : List LinuxK} {os : List OSWitness.Standard.V1ProcessFrame.Source},
    PathOf (cycleEdge main) k s xs ks os l t →
    (∀ p ∈ xs, ∃ op : Listing.Op, keepsSigned op = true ∧ Pac.KeyOk op.encode ∧
      Cursor E.code p.pre p.pre.regs._PC op.encode) →
    Pac.Signing (seeReset s).regs → IsaWitness.Std.Simd.Enabled s → IsaWitness.Std.Simd.Enabled t := by
  intro k l s t xs ks os path
  induction path with
  | nil => exact fun _ _ en => en
  | cons pos edge rest ih =>
    intro each sign en
    subst pos
    obtain ⟨op, ok, key, cur⟩ := each _ (List.Mem.head _)
    have cycle := edge.2.2.2.2.2.1
    have el := edge.2.2.2.2.2.2.2
    have kept := Pac.step_keeps cur.ready cur.bt cur.sep sign key cycle el
    apply ih (fun q h => each q (List.Mem.tail _ h)) (Pac.signing_keeps kept sign)
    rcases Bool.or_eq_true_iff.mp ok with old | pac
    · simp only [keepsVectors, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at old
      exact enabledStep edge cur (old.symm.imp (fun h => ⟨h.1, IsaWitness.Std.Simd.keeps_of_check h.2⟩) id) en
    · have hw := (Bool.or_eq_true_iff.mp pac).imp beq_iff_eq.mp beq_iff_eq.mp
      refine (IsaWitness.Release.Export.PacVectors.pac_cycle_vectors cur.ready cur.bt
        ⟨sign.pauth, sign.published, sign.qarma3, sign.free⟩ hw
        (Pac.cycle_of_run cur.ready ?_ cycle el)).1 en
      intro sF sX drawn d cs e s1 hre cl hc er see
      rcases hw with h | h
      · rw [← h] at cl ⊢
        obtain ⟨_, z, er', hz, -⟩ := Pac.first_pass d cl cs hc sX
        rw [er'] at er; cases er
        rw [hz, see_get]; exact Pac.second_pass
      · have hready := cur.ready
        rw [← h] at hready hre cl
        exfalso
        rcases Pac.check_word hready cur.bt sign hre d cs cl hc with ⟨_, er', -⟩ | ⟨_, er', -⟩
        · rw [er'] at er; cases er
        · rw [er'] at er; cases er; cases see

def signedSnap (s : State) (x : Simd.Snap) (u : State) : Prop :=
  Pac.SameKey s u ∧ Simd.atSnap s x u

/-- Restrict the plan once. The recorded rows then establish both the key
    invariant and the vector control check throughout the path. -/
theorem Contract.liftSigned {plan : AccessPlan} {E : Env} {scope : VA → Prop}
    {base pc next : BitVec 64} {text : Listing.Text} {width : Nat → Nat}
    {n : Nat} {s : State} {a z : StateSnap} (l : Layout.Placed plan E base text width)
    (sign : Pac.Signing (seeReset s).regs)
    (keys : VectorKeys.code ⟨base, text, width⟩ = true)
    (test : ((List.range text.count).all fun i => keepsSigned (text.op i)) = true)
    (h : ∀ p, Layout.Placed p E base text width → RecordedContractN p E scope n pc next
      (fun u => atSnap s a u ∧ Pac.SameKey s u) (atSnap s z)) (v : IsaWitness.Std.Simd.Bank) :
    Contract plan E scope n pc next (signedSnap s ⟨a,v⟩) (signedSnap s ⟨z,v⟩) := by
  intro u start pre
  let f : Claim.Code := ⟨base, text, width⟩
  have here : Claim.Loaded plan E [f] := l
  have rows : ∀ p op al, onlyIn [f] plan p = some (op, al) →
      keepsSigned op = true ∧ Pac.KeyOk op.encode := by
    intro p op al hp
    obtain ⟨⟨g, mem, i, hi, rfl⟩, eq⟩ := onlyIn_some hp
    obtain rfl := List.mem_singleton.mp mem
    have row := (loaded_each here f (by simp)).planAt i hi
    rw [eq] at row
    cases row
    exact ⟨List.all_eq_true.mp test i (List.mem_range.mpr hi),
      VectorKeys.sound (VectorKeys.atIndex keys hi)⟩
  obtain ⟨t, ran, stop, out, log⟩ := h (onlyIn [f] plan) (loaded_onlyIn here) u start ⟨pre.2.1, pre.1⟩
  have key := pre.1.recorded sign (fun p op al hp => (rows p op al hp).2) ran log
  refine ⟨t, .ofScalar ran (recorded_wider log), stop, key, out,
    (show IsaWitness.Std.Simd.bank t = IsaWitness.Std.Simd.bank u from funext ran.vec).trans pre.2.2.1, ?_⟩
  obtain ⟨xs, ks, os, path, _, each⟩ := log.visits 0 (OSWitness.Standard.v1QuietK 0 0)
  refine enabledSignedPath (E := E) path (fun p hp => ?_) (sameKey_signing pre.1 sign) pre.2.2.2
  obtain ⟨_, _, op, al, placed, row⟩ := each p hp
  exact ⟨op, (rows _ _ _ placed).1, (rows _ _ _ placed).2, row.cursor⟩

/-- A vector segment may change the bank. Its log still proves the signing invariant. -/
theorem Contract.withKey {plan : AccessPlan} {E : Env} {scope : VA → Prop}
    {base pc next : BitVec 64} {text : Listing.Text} {width : Nat → Nat}
    {n : Nat} {s : State} {a z : Simd.Snap} (l : Layout.Placed plan E base text width)
    (sign : Pac.Signing (seeReset s).regs)
    (keys : VectorKeys.code ⟨base, text, width⟩ = true)
    (h : ∀ p, Layout.Placed p E base text width → Contract p E scope n pc next
      (Simd.atSnap s a) (Simd.atSnap s z)) :
    Contract plan E scope n pc next (signedSnap s a) (signedSnap s z) := by
  intro u start pre
  let f : Claim.Code := ⟨base, text, width⟩
  have here : Claim.Loaded plan E [f] := l
  have rows : ∀ p op al, onlyIn [f] plan p = some (op, al) → Pac.KeyOk op.encode := by
    intro p op al hp
    obtain ⟨⟨g, mem, i, hi, rfl⟩, eq⟩ := onlyIn_some hp
    obtain rfl := List.mem_singleton.mp mem
    have row := (loaded_each here f (by simp)).planAt i hi
    rw [eq] at row
    cases row
    exact VectorKeys.sound (VectorKeys.atIndex keys hi)
  obtain ⟨t, log, stop, out⟩ := h (onlyIn [f] plan) (loaded_onlyIn here) u start pre.2
  obtain ⟨xs, ks, os, path, _, each⟩ := log.visits 0 (OSWitness.Standard.v1QuietK 0 0)
  have key : Pac.SameKey u t := by
    refine ⟨log.run.agree, Pac.path_keeps (E := E) path (fun p hp => ?_) (sameKey_signing pre.1 sign)⟩
    obtain ⟨win, _, op, al, placed, row⟩ := each p hp
    exact ⟨win, op.encode, row.code, rows _ _ _ placed⟩
  refine ⟨t, ⟨log.run, fun main k => ?_⟩, stop, sameKey_trans pre.1 key, out⟩
  obtain ⟨xs', ks', os', path', len, each'⟩ := log.visits main k
  refine ⟨xs', ks', os', path', len, fun p hp => ?_⟩
  obtain ⟨win, walk, op, al, placed, row⟩ := each' p hp
  exact ⟨win, walk, op, al, (onlyIn_some placed).2, row⟩
end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
