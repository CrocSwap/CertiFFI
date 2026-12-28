/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RecordedPlan
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedPair

/-! A pilot can run inside a larger writable region. Restrict its privacy
obligation to actual stores, leaving the public envelope spill slots alone. -/
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CT0Route CT0Decode CT0Plan EntryCT0
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000

variable {plan : AccessPlan} {E : Env} {P : VA → Prop} {n : Nat}
  {a z : State} {c : Context} {R : VA → Prop}

/-- A virtual-address obligation, independent of the physical secrecy label. -/
def StoresIn (plan : AccessPlan) (E : Env) (P : VA → Prop) (a : State) (n : Nat)
    (R : VA → Prop) :=
  ∀ (p : RunStep) op d j, j < n → Trace j a p.pre → plan p.pre.regs._PC = some (op,d) →
    Retired E P p op d → ∀ b : CertiFFI.Card.Entry.Access,
      CertiFFI.Card.Entry.shape op = .memory b → b.write = true →
      ∀ i < b.size, R (b.addr p.pre + BitVec.ofNat 64 i)

theorem Project.ofFootprint (kernel : LinuxK) (log : Recorded plan E P n a z)
    (cover : Covered plan) (stores : StoresIn plan E P a n R)
    (secret : ∀ q, R q → P q → TagClosed E.writes q →
      Destination (fun pa => ¬ c.sec pa) (seeReset a) q 1) :
    Project plan E P c a n := by
  intro p op d j hj pre pc retired cyc setup zero point branch
  obtain ⟨check,align⟩ := cover _ _ _ pc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,pos,_,_,walk,_,_⟩ := log.lookupWithWalk 0 kernel hj pre
  rw [pos] at walk
  refine pilotStep point check (atPilotAlign retired align) ?_ branch cyc setup zero
  apply StorePrivate.ofFootprint retired walk
  intro b sh write i hi
  exact secret _ (stores p op d j hj pre pc retired b sh write i hi)

def privateWrites (args : CtSignArgs) (q : VA) :=
  inRange (args.sp0 - 4128#64) 4096 q ∨ ctOutScope args q

theorem privateWrites.excludesSaved {args : CtSignArgs} {L : CtKernelLayout}
    (dis : CtSignDisjoint L args) {j : Nat} (lo : 4096 ≤ j) (hi : j < 4128) :
    ¬ privateWrites args (args.sp0 - 4128#64 + BitVec.ofNat 64 j) := by
  rintro (⟨k,hk,eq⟩|out)
  · have cancel := congrArg (fun v => v - (args.sp0 - 4128#64)) eq
    simp only [BitVec.add_comm (args.sp0 - 4128#64),BitVec.add_sub_cancel] at cancel
    have same := congrArg BitVec.toNat cancel
    simp only [BitVec.toNat_ofNat] at same
    omega
  exact dis.stack_out _ ⟨j,hi,rfl⟩ out

/-- From a shared signer entry, carry private destinations through the
prefix to the pilot entry. The last 32 stack bytes are never assumed secret. -/
theorem privateDestination (i : Fin 2)
    (label : c.sec = ctSignExitSec Shared.args (Shared.state i))
    (front : Walks (seeReset (Shared.state i)) (seeReset a))
    {q : VA} (inside : privateWrites Shared.args q) :
    Destination (fun pa => ¬ c.sec pa) (seeReset a) q 1 := by
  have wr : ctWriteScope Shared.args q := by
    rcases inside with ⟨j,hj,rfl⟩|out
    · exact .inl ⟨j,by omega,rfl⟩
    exact .inr out
  have sec : ctSignExitSecretVA Shared.args q := by
    rcases inside with stack|out
    · exact .inl (.inr (.inr stack))
    exact .inr out
  apply CT0Destination.carry front
  rw [Shared.reset,label]
  apply CT0Destination.initial
  · intro j hj
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero]
    exact sec
  intro j hj
  obtain rfl : j = 0 := by omega
  rw [BitVec.add_zero]
  have m := Shared.writePA i wr
  unfold Leak.el0WritePA? at m
  cases e : Translate.el0Write? (Shared.state i) q with
  | none => simp [e] at m
  | some => rfl

theorem Project.ofInner (kernel : LinuxK) (log : Recorded plan E P n a z)
    (cover : Covered plan) (stores : StoresIn plan E P a n (privateWrites Shared.args))
    (i : Fin 2) (label : c.sec = ctSignExitSec Shared.args (Shared.state i))
    (front : Walks (seeReset (Shared.state i)) (seeReset a)) :
    Project plan E P c a n :=
  ofFootprint kernel log cover stores (fun _ inside _ _ => privateDestination i label front inside)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
end
