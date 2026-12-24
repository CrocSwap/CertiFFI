/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedLookup
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PlanPrefix

/-! Read decoder views from the instruction retired at a reached prefix.
The PC fixes the operation and alignment. The execution fixes both states. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CT0Plan CT0Route CT0KernelEnv CT0ScIsZero CT0Decode
open OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

variable {plan : AccessPlan} {E : Env} {P : BitVec 64 → Prop} {n i : Nat}
  {a z s t : State} {c : Context}

/-- The local decoder consumes the existing retirement record. For setup
alone use a singleton point, so a branch never needs a second execution. -/
def Project (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) (c : Context) (a : State) (n : Nat) :=
  ∀ (p : RunStep) op align i, i < n → Trace i a p.pre → plan p.pre.regs._PC = some (op,align) →
    Retired E P p op align → UserCycle Rat fullInventory p.pre p.post →
    Setup c.r0 (seeReset p.pre) → p.post.regs.PSTATE.BTYPE = 0#2 → ∀ q : Point,
    (∀ x, op = .condBranch x → Fixed q p.pre) →
    (rule q op).view c E p.pre ∧ Setup c.r0 (seeReset p.post)

/-- The cycle at a reached prefix is in the record, and it ends with branch type zero. -/
theorem lookupZero (kernel : LinuxK) (clears : E.clears) (log : Recorded plan E P n a z)
    (lt : i < n) (pre : Trace i a s) (next : UserCycle Rat fullInventory s t) :
    ∃ p : RunStep, ∃ op align, p.pre = s ∧ p.post = t ∧ plan s.regs._PC = some (op,align) ∧
      Retired E P p op align ∧ p.post.regs.PSTATE.BTYPE = 0#2 := by
  obtain ⟨_,_,_,p,_,_,_,op,align,_,_,_,_,pos,edge,within,pc,r⟩ := log.lookup 0 kernel lt pre
  obtain ⟨_,_,_,_,_,clear⟩ := within
  refine ⟨p,op,align,pos,?_,pc,r,clear clears⟩
  subst s
  injection edge.2.2.2.2.2.1.symm.trans next.1

theorem setup (kernel : LinuxK) (clears : E.clears) (log : Recorded plan E P n a z)
    (project : Project plan E P c a n) (init : Setup c.r0 (seeReset a))
    (bound : i ≤ n) (pre : Trace i a s) : Setup c.r0 (seeReset s) := by
  induction i generalizing s with
  | zero => cases pre; exact init
  | succ i ih =>
    obtain ⟨u,front,cyc⟩ := unsnoc pre
    have start := ih (by omega) front
    obtain ⟨p,op,d,rfl,rfl,pc,h,zero⟩ := lookupZero kernel clears log bound front cyc
    exact (project p op d i bound front pc h cyc start zero ⟨fun _ => true,fun t => t = p.pre⟩
      (fun _ _ => ⟨⟨_,rfl⟩,fun t eq => by rw [show t = p.pre from eq]⟩)).2

theorem view (kernel : LinuxK) (clears : E.clears) (log : Recorded plan E P n a z)
    (project : Project plan E P c a n) (init : Setup c.r0 (seeReset a))
    (lt : i < n) (pre : Trace i a s) (cyc : UserCycle Rat fullInventory s t)
    {op : Listing.Op} {d : Nat} (pc : plan s.regs._PC = some (op,d)) (q : Point)
    (branch : ∀ x, op = .condBranch x → Fixed q s) :
    Setup c.r0 (seeReset s) ∧ (rule q op).view c E s := by
  have hs := setup kernel clears log project init (Nat.le_of_lt lt) pre
  obtain ⟨p,y,w,rfl,rfl,hit,h,zero⟩ := lookupZero kernel clears log lt pre cyc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans pc))
  exact ⟨hs,(project p _ _ i lt pre hit h cyc hs zero q branch).1⟩


/-- A listing is bound by PC. Different visits to one word use the same
operation but recover permissions from the actual state at each visit. -/
def BoundAt (plan : AccessPlan) (c : Context) (l : Listing.Text) (align : Nat → Nat) :=
  ∀ k, k < l.count → plan (c.pc l k) = some (l.op k,align k)

def Bound (plan : AccessPlan) (c : Context) (l : Listing.Text) (align : Listing.Op → Nat) :=
  BoundAt plan c l (fun k => align (l.op k))

variable {l : Listing.Text} {align : Listing.Op → Nat} {I : State → Prop}

theorem projectRow {d : Nat → Nat} (kernel : LinuxK) (clears : E.clears) (bound : BoundAt plan c l d)
    (log : ∀ a, I a → ∃ z, Recorded plan E P n a z)
    (proj : ∀ a, I a → Project plan E P c a n)
    (init : ∀ a, I a → Setup c.r0 (seeReset a))
    {k : Nat} (hk : k < l.count) (lt : i < n) (hit : reached I i s)
    (pc : s.regs._PC = c.pc l k) (cyc : UserCycle Rat fullInventory s t)
    (q : Point) (branch : ∀ x, l.op k = .condBranch x → Fixed q s) :
    Setup c.r0 (seeReset s) ∧ (rule q (l.op k)).view c E s := by
  obtain ⟨a,ha,pre⟩ := hit
  obtain ⟨_,steps⟩ := log a ha
  exact view kernel clears steps (proj a ha) (init a ha) lt pre cyc
    (d := d k) (by rw [pc]; exact bound k hk) q branch

theorem projectAt (kernel : LinuxK) (clears : E.clears) (bound : Bound plan c l align)
    (log : ∀ a, I a → ∃ z, Recorded plan E P n a z)
    (proj : ∀ a, I a → Project plan E P c a n)
    (init : ∀ a, I a → Setup c.r0 (seeReset a))
    {k : Nat} (hk : k < l.count) (lt : i < n) (hit : reached I i s)
    (pc : s.regs._PC = c.pc l k) (cyc : UserCycle Rat fullInventory s t)
    (q : Point) (branch : ∀ x, l.op k = .condBranch x → Fixed q s) :
    Setup c.r0 (seeReset s) ∧ (rule q (l.op k)).view c E s :=
  projectRow kernel clears bound log proj init hk lt hit pc cyc q branch

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
end
