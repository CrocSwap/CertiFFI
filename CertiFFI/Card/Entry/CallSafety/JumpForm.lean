/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ThroughClaim

/-! Definitions and three small facts. A jump through a pointer (`BR`) as the LAST step of our function. The called function returns to OUR caller. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Through
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false

/-! ## Why the words of a call don't fit -/
/-- At our own return address stands no code that Lean knows (`Env.Safe.miss`). So what a caller owes for a CALL can never be supplied at a jump … -/
theorem no_supplied {E : Env} {target : BitVec 64} {room : Nat} {v : State} (good : E.Safe) (home : v.regs.gpr[30] = E.ret) : ¬ Supplied E target room v := by
  intro h
  obtain ⟨w, code⟩ := h.back
  exact good.miss _ w code home

/-- … and no function behaves, there, as `Library.Behaves` says. With these words the assumption about a jump would say nothing, or would be false of every function. -/
theorem no_behaves {c : Library.Contract} {E : Env} {room : Nat} {v : State} (good : E.Safe) (home : v.regs.gpr[30] = E.ret) : ¬ Library.Behaves c E room v := by
  rintro ⟨_, _, _, _, back⟩
  obtain ⟨_, w, code, _⟩ := back.ready
  exact good.miss _ w code home

/-! ## The words for a jump -/
/-- The machine directly behind a `BR` to `pc`. `BTYPE` is 1 (`BR X16`, `BR X17`, or a page that is not guarded) or 3. `bti c` permits 1, not 3. -/
def LandedByJump (E : Env) (pc : BitVec 64) (s : State) : Prop :=
  s.regs._PC = pc ∧ (s.regs.PSTATE.BTYPE = 1#2 ∨ s.regs.PSTATE.BTYPE = 3#2) ∧ ∃ w, E.code pc w ∧ Ready s pc w ∧ Small s ∧
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s) ∧ ∀ p v, E.code p v → FetchAt s p v

/-- One step leads from `u` to `v`: to `target`, and all general registers are as before, x30 too. -/
structure Jumps (E : Env) (target : BitVec 64) (u v : State) : Prop where
  step : Run (anyBranch E) 1 u v
  there : LandedByJump E target v
  registers : v.regs.gpr = u.regs.gpr

/-- The function that was started in `s` really comes to its jump at `pc`, without having returned before, and the jump leads to `target`, in the state `v`. -/
def Leaves (E : Env) (s : State) (pc target : BitVec 64) (v : State) : Prop :=
  ∃ k u, Library.Way (Library.Home E s) k s u ∧ At E pc u ∧ Jumps E target u v ∧ Walks (seeReset s) (seeReset v)

/-- What our function owes at the jump. `home`, `sp`: x30 is our own return address again, and the stack pointer is that of our entry. So the return of the called function is ours. -/
structure SuppliedLast (E : Env) (s : State) (target : BitVec 64) (room : Nat) (v : State) : Prop where
  ready : LandedByJump E target v
  home : v.regs.gpr[30] = E.ret
  sp : v.regs.SP_EL0 = s.regs.SP_EL0
  stack : ByteBudget E v (v.regs.SP_EL0 - BitVec.ofNat 64 room) room
  aligned : v.regs.SP_EL0.toNat % 16 = 0

/-- `Library.Back` without `ready`: which code stands at our return address is not known, and our own return says nothing about it either. -/
structure BackHome (c : Library.Contract) (E : Env) (room : Nat) (v t : State) : Prop where
  walk : Walks (seeReset v) (seeReset t)
  saved : ∀ j (h : j < 31), 19 ≤ j → j ≠ 30 → t.regs.gpr[j] = v.regs.gpr[j]
  float : Library.LowFloats v t
  same : ∀ q, Untagged q → ¬ c.Changes v q → ¬ Library.Stack room v q → memory t q = memory v q
  gives : c.Gives v t

def BehavesLast (c : Library.Contract) (E : Env) (room : Nat) (v : State) : Prop :=
  ∃ n t, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ Library.Way (Library.Until E v) n v t ∧ BackHome c E room v t

/-- THE ASSUMPTION for the jumps at `jumps` (distances from the load address). With no jump in the list it asks nothing. -/
def Target.HoldsLast (b : Target) (jumps : List Nat) (m : b.Model) (base : BitVec 64) (E : Env) (s : State) (fs : List Code) : Prop :=
  let target := b.pointer.address s
  target ≠ 0#64 → jumps ≠ [] → (∃ w, E.code target w) ∧ Apart target fs ∧
  ∀ pc ∈ jumps.map (fun d => base + BitVec.ofNat 64 d), ∀ v, Leaves E s pc target v → SuppliedLast E s target b.room v →
    (b.contract m).Owes b.room E v → BehavesLast (b.contract m) E b.room v

theorem holdsLast_nil (b : Target) (m : b.Model) (base : BitVec 64) (E : Env) (s : State) (fs : List Code) : b.HoldsLast [] m base E s fs :=
  fun _ no => absurd rfl no

/-- What the assumption gives our function at its end: the called function's return IS our return. -/
theorem comes_home {c : Library.Contract} {E : Env} {s v : State} {target : BitVec 64} {room : Nat} (ours : SuppliedLast E s target room v) (does : BehavesLast c E room v) :
    ∃ n t, Library.Way (Library.Until E v) n v t ∧ t.regs._PC = E.ret ∧ t.regs.SP_EL0 = s.regs.SP_EL0 ∧ BackHome c E room v t := by
  obtain ⟨n, t, at_, way, back⟩ := does
  exact ⟨n, t, way, at_.1.trans ours.home, at_.2.trans ours.sp, back⟩

#print axioms no_supplied
#print axioms no_behaves
#print axioms holdsLast_nil
#print axioms comes_home
end CertiFFI.Card.Entry.CallSafety.Claim.Through
end
