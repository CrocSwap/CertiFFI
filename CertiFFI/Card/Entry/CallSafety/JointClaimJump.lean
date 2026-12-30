/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.JumpStep
/-! One more rule for a proof with the joint claim: `Rest.jump`, the end by a jump through a pointer (`BR Xn`) into an assumed function. x30 is our own return address again and the stack is given back, so the return of that function is ours.
Only for functions without vector registers and exits, and for `quiet`. -/
open IsaWitness.Release.Export.KitMem (Untagged)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Way LowFloats Home)
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {Done : History → State → Prop} {s : State} {h : History} {pc : BitVec 64} {out : StateSnap}

/-- What the assumed function finds in its first state `v`: registers, stack pointer and memory of `out`. -/
structure Handed (s : State) (out : StateSnap) (v : State) : Prop where
  walk : Walks (seeReset s) (seeReset v)
  regs : v.regs.gpr = out.g
  sp : v.regs.SP_EL0 = out.sp
  mem : ∀ q, Untagged q → memory v q = out.V q

/-- What must be known of our function at a `BR Xn` to the assumed function number `k`, whose address stands at `p`. -/
structure JumpSite (E : Env) (fars : List Far) (s : State) (k : Nat) (p : Place) (pc target : BitVec 64) (rn : BitVec 5) (room : Nat) (out : StateSnap) : Prop where
  far : ∃ f, fars[k]? = some f ∧ f.outside = .quiet ∧ f.entry = .behind p ∧ f.target = target ∧ pc ∈ f.places .last
  code : E.code pc (Branch.BR.encode ⟨rn⟩)
  there : ∃ w, E.code target w
  register : rn.toNat < 31
  holds : out.g[rn.toNat] = target
  lr : out.g[30] = s.regs.gpr[30]
  sp : out.sp = s.regs.SP_EL0
  stack : ByteBudget E s (out.sp - BitVec.ofNat 64 room) room
  level : out.sp.toNat % 16 = 0

/-- The end by a jump. `assume` is `Assumption.Holds` for this place. `post`: for EVERY first state `v` and EVERY return `t` that the contract allows. -/
theorem Rest.jump {k : Nat} {p : Place} {target : BitVec 64} {rn : BitVec 5} {room : Nat} {c : Library.Contract} {signs : Bool} {own : Own} (good : E.Safe) (det : CodeDet E.code)
    (link : s.regs.gpr[30] = E.ret)
    (assume : ∀ v, Comes .quiet fars own E s (.behind p) .last pc target h v → Owed E s (.behind p) .last target room v → c.Owes room E v → Behaves .quiet signs .last c E room v own h)
    (site : JumpSite E fars s k p pc target rn room out) (owes : ∀ v, Handed s out v → c.Owes room E v)
    (post : ∀ v t, Handed s out v → Through.BackHome c E room v t → t.regs._PC = E.ret → t.regs.SP_EL0 = s.regs.SP_EL0 → LowFloats s t → Done (⟨k, v, t, .none⟩ :: h) t) :
    Rest plan E scope fars Done s h pc out lands := by
  intro u sofar here snap
  obtain ⟨f, some, quiet, name, aim, place⟩ := site.far
  obtain ⟨v, jumps, walk, regs, height, mem⟩ := Through.stepBr good det site.code site.there site.register site.holds here snap
  have handed : Handed s out v := ⟨walk, regs, height, mem⟩
  have home : v.regs.gpr[30] = E.ret := by rw [regs, site.lr, link]
  have top : v.regs.SP_EL0 = s.regs.SP_EL0 := height.trans site.sp
  have behaves := assume v ⟨u, sofar.passed, here, jumps, walk⟩
    ⟨jumps.there, ⟨home, top⟩, by rw [height]; exact site.stack.carry walk, by rw [height]; exact site.level⟩ (owes v handed)
  refine .last some (by rw [here.1]; exact place) (by rw [name, aim]; exact jumps) (fun no => by rw [name] at no; cases no) top home (by rw [quiet]; exact behaves.1) ?_
  rw [quiet]
  intro d r came
  obtain rfl : r = Dealt.none := came.2
  have back : Through.BackHome c E room v d := behaves.2 d .none came
  exact post v d handed back (came.1.1.1.trans home) (came.1.1.2.trans top) (low_trans (low_trans sofar.floats (low_run jumps.step)) back.float)
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
