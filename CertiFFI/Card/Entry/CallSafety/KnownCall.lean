/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutEdge
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.RecordedBranch

/-! Calls between placed functions of one image. A direct branch to another
listing is a tail call: the return address in X30 is still the caller's, so the
public contract of the callee applies at the branch target without change. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.KnownCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- Rows of the first plan win. The second one covers the other functions. -/
def both (p q : AccessPlan) : AccessPlan := fun a => (p a).or (q a)

section Plans
variable {p q : AccessPlan} {E : Env} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat}

theorem first (h : Layout.Placed p E base t width) : Layout.Placed (both p q) E base t width :=
  ⟨h.code, fun i hi => by simp [both, h.planAt i hi], h.positive, h.valid⟩

theorem later (h : Layout.Placed q E base t width)
    (free : ∀ i < t.count, (p (Layout.pc base t i)).isNone = true) :
    Layout.Placed (both p q) E base t width :=
  ⟨h.code, fun i hi => by simp [both, Option.isNone_iff_eq_none.mp (free i hi), h.planAt i hi],
    h.positive, h.valid⟩
end Plans

/-- An unconditional branch whose encoded destination is `target`. -/
def tailOK (base : BitVec 64) (t : Listing.Text) (i : Nat) (target : BitVec 64) :=
  decide (i < t.count) && wordContinuesOk (t.words i) &&
    decide ((t.words i).extractLsb' 12 20 ≠ 0xD69F0#20) &&
    match t.op i with
    | .jump imm => decide (Table.destination (Layout.pc base t i) imm = target)
    | _ => false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {base childBase : BitVec 64}
  {t child : Listing.Text} {width childWidth : Nat → Nat} {i : Nat} {s u v dst : State}
  {out : StateSnap}

/-- Take the branch. The state at the entry of the callee keeps every register. -/
theorem tail (caller : Layout.Placed plan E base t width)
    (callee : Layout.Placed plan E childBase child childWidth) (live : 0 < child.count)
    (good : E.Safe) (det : CodeDet E.code)
    (ok : tailOK base t i (Layout.pc childBase child 0) = true)
    (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u) :
    ∃ v, Run E 1 u v ∧ Recorded plan E scope 1 u v ∧
      At E (Layout.pc childBase child 0) v ∧ atSnap s { out with fl := none } v := by
  simp only [tailOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨fit,continues⟩,plain⟩,target⟩ := ok
  have hi := of_decide_eq_true fit
  have entry := callee.code 0 live
  split at target
  · rename_i imm op
    have dest := of_decide_eq_true target
    have valid := caller.valid i hi
    have cf := valid.classified
    have enc := valid.encoded
    have mem := caller.code i hi
    have placed := caller.planAt i hi
    rw [op] at cf enc placed
    change classifyForm (t.words i) = some Branch.B.form at cf
    change Branch.B.encode imm = t.words i at enc
    rw [← enc] at cf mem continues plain
    have low : (Table.destination (Layout.pc base t i) imm).toNat < 2^55 := by
      rw [dest]
      have := good.low _ _ entry
      omega
    have nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Branch.B.encode imm) = true := by
      unfold IsaWitness.Release.Export.CardNoRetry.NonRaiserWord
      rw [cf]
      decide +kernel
    obtain ⟨v,run,atV,after,log⟩ := Recorded.jump (P := scope) good det imm mem entry placed
      (continues_of_ok continues) (of_decide_eq_true plain) nr cf low dest cursor snap
    exact ⟨v,run,log,atV,after⟩
  · contradiction

/-- Read the callee's final state from the caller's entry. The caller has not moved
SP or written memory, so both frames describe the same bytes. -/
theorem lift {g : Vector (BitVec 64) 31} (after : atSnap s out v)
    (sp : out.sp = s.regs.SP_EL0) (mem : out.V = Translate.el0ReadByte? (seeReset s))
    (h : atState v g v.regs.SP_EL0 none (Translate.el0ReadByte? (seeReset v)) dst) :
    atState s g s.regs.SP_EL0 none (Translate.el0ReadByte? (seeReset s)) dst :=
  ⟨after.1.trans h.1, h.2.1, h.2.2.1.trans (after.2.2.1.trans sp), trivial,
    fun q hq => (h.2.2.2.2 q hq).trans ((after.2.2.2.2 q hq).trans (congrFun mem q))⟩

end CertiFFI.Card.Entry.CallSafety.KnownCall
end
