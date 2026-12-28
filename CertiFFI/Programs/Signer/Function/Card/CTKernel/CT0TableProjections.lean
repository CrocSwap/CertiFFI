/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableRun
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RecordedPlan
public import CertiFFI.Card.Interrupt.Entry.RecordedReplay

open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectBlocks
open CT0Recorded CT0Route CT0Decode CT0Plan CT0ScIsZero
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false
set_option maxRecDepth 40000

variable {E : Env} {plan : AccessPlan} {P : VA → Prop} {base leaf : VA}
  {a z : State} {c : Context}

def ReturningRows (E : Env) (P : VA → Prop) (a : State) (main : Nat) (k : LinuxK) :=
  ∀ m u, Run E m a u → u.regs._PC = E.ret →
    ∀ xs ks os, PathOf (cycleEdge main) k a xs ks os k u → xs.length = m →
      (∀ p ∈ xs, Within E p) →
      ∀ p ∈ xs.tail, ∀ w, Cursor E.code p.pre p.pre.regs._PC w → OrdinaryRow P p w

def ViewsAt (n : Nat) (E : Env) (P : VA → Prop) (plan : AccessPlan) (a : State) (c : Context) :=
  ∀ j, j < n → ∀ s t, Trace j a s → UserCycle Rat fullInventory s t →
    ∃ p : RunStep, ∃ op d, p.pre = s ∧ p.post = t ∧ plan s.regs._PC = some (op,d) ∧
      Retired E P p op d ∧ Setup c.r0 (seeReset s) ∧
      ∀ q : Point, (∀ x, op = .condBranch x → Fixed q s) → (rule q op).view c E s

theorem projectAt {n : Nat} (clears : E.clears) (log : Recorded plan E P n a z) (stop : z.regs._PC = E.ret)
    (kernel : LinuxK) (cover : Covered plan)
    (decode : ∀ (p : RunStep) (op : Listing.Op) (d : Nat), plan p.pre.regs._PC = some (op,d) →
      Retired E P p op d → OrdinaryRow P p op.encode)
    (init : Setup c.r0 (seeReset a))
    (priv : ∀ q, P q → TagClosed E.writes q →
      Destination (fun pa => ¬ c.sec pa) (seeReset a) q 1) :
    (∀ main k, ReturningRows E P a main k) ∧ ViewsAt n E P plan a c := by
  refine ⟨fun main k => recordedReturningRows log main k decode stop,?_⟩
  intro j lt s t pre cyc
  have proj := Project.ofPlan kernel log cover priv
  have before := CT0Recorded.setup kernel clears log proj init (Nat.le_of_lt lt) pre
  obtain ⟨p,op,d,rfl,rfl,pc,h,zero⟩ := CT0Recorded.lookupZero kernel clears log lt pre cyc
  exact ⟨p,op,d,rfl,rfl,pc,h,before,fun q br =>
    (proj p op d j lt pre pc h cyc before zero q br).1⟩

abbrev Views := ViewsAt 1320

theorem project (clears : E.clears) (log : Recorded plan E P 1320 a z) (stop : z.regs._PC = E.ret)
    (kernel : LinuxK) (cover : Covered plan)
    (decode : ∀ (p : RunStep) (op : Listing.Op) (d : Nat), plan p.pre.regs._PC = some (op,d) →
      Retired E P p op d → OrdinaryRow P p op.encode)
    (init : Setup c.r0 (seeReset a))
    (priv : ∀ q, P q → TagClosed E.writes q →
      Destination (fun pa => ¬ c.sec pa) (seeReset a) q 1) :
    (∀ main k, ReturningRows E P a main k) ∧ Views E P plan a c :=
  projectAt clears log stop kernel cover decode init priv

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
