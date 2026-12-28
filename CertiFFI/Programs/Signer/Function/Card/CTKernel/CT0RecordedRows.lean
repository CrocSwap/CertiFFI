/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0StoreJoin
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PairSetup

/-! One plan serves both replay and CT0. Check each PC once. Keep the store
footprint and any additional read headroom at the actual dynamic visit. -/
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

def RowsChecked (plan : AccessPlan) :=
  ∀ pc op d, plan pc = some (op,d) → recordedCheck d op = true

theorem planAt_checked {ls : List Listing.Text} {width : Listing.Text → Nat → Nat}
    (ok : ∀ l ∈ ls, ∀ k < l.count, recordedCheck (width l k) (l.op k) = true) :
    RowsChecked (planAt c width ls) := by
  intro pc op d hit
  obtain ⟨t,mem,k,hk,_,eq⟩ := planAt_hit hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ok t mem k hk

def RowExtras (plan : AccessPlan) (E : Env) (P : VA → Prop) (a : State) (n : Nat) :=
  ∀ (p : RunStep) op d j, j < n → Trace j a p.pre → plan p.pre.regs._PC = some (op,d) →
    Retired E P p op d → ExtraAt d p.pre op

theorem RowExtras.empty : RowExtras plan E P a 0 := by
  intro p op d i lt
  exact (Nat.not_lt_zero i lt).elim

theorem RowExtras.one {op : Listing.Op} {d : Nat} (placed : plan a.regs._PC = some (op,d))
    (extra : ExtraAt d a op) : RowExtras plan E P a 1 := by
  intro p other b i lt pre hit _
  obtain rfl : i = 0 := by omega
  cases pre
  rw [placed] at hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
  exact extra

theorem RowExtras.append {u : State} {m : Nat} (left : RowExtras plan E P a n)
    (run : Trace n a u) (right : RowExtras plan E P u m) : RowExtras plan E P a (n + m) := by
  intro p op d i lt pre hit retired
  by_cases earlier : i < n
  · exact left p op d i earlier pre hit retired
  have whole : Trace (n + (i - n)) a p.pre := by rwa [Nat.add_sub_of_le (by omega)]
  exact right p op d (i - n) (by omega) (dropPrefix run whole) hit retired

theorem Project.ofRows (kernel : LinuxK) (log : Recorded plan E P n a z)
    (cover : RowsChecked plan) (extra : RowExtras plan E P a n) (stores : StoresIn plan E P a n R)
    (secret : ∀ q, R q → P q → TagClosed E.writes q →
      Destination (fun pa => ¬ c.sec pa) (seeReset a) q 1) :
    Project plan E P c a n := by
  intro p op d j hj pre pc retired cyc setup zero point branch
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,pos,_,_,walk,_,_⟩ := log.lookupWithWalk 0 kernel hj pre
  rw [pos] at walk
  refine recordedStep point (cover _ _ _ pc) retired ?_
    (extra p op d j hj pre pc retired) branch cyc setup zero
  apply StorePrivate.ofFootprint retired walk
  intro b sh write i hi
  exact secret _ (stores p op d j hj pre pc retired b sh write i hi)

theorem Project.ofInnerRows (kernel : LinuxK) (log : Recorded plan E P n a z)
    (cover : RowsChecked plan) (extra : RowExtras plan E P a n)
    (stores : StoresIn plan E P a n (privateWrites Shared.args))
    (i : Fin 2) (label : c.sec = ctSignExitSec Shared.args (Shared.state i))
    (front : Walks (seeReset (Shared.state i)) (seeReset a)) :
    Project plan E P c a n :=
  ofRows kernel log cover extra stores (fun _ inside _ _ => privateDestination i label front inside)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
end
