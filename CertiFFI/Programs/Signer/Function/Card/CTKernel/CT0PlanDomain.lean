/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PlanPrefix

/-! From timed prefixes and reached states to checked route inputs.
A static call site may be visited repeatedly, each time with a different child. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Plan
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Walk.OpStep (Timed)
open CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CT0Route CT0Decode CT0KernelEnv CT0ScIsZero CT0Caller CT0LabelPlan
set_option autoImplicit false

variable {t : Listing.Text} {c : Context} {L : Labels} {P : State → Prop}
    {cost : Nat → Nat} {a k y n site extra i j : Nat}

/-- Only the indicated site can call, with a constant duration on each visit.
Existence of the call requires a separate bound `site < t.count` or an actual
visit. No reachability or in-range assumption is obtained from this check. -/
def SingleCall (t : Listing.Text) (cost : Nat → Nat) (site extra : Nat) :=
  ∀ r : Fin t.count,
    (ordinary (t.flow r.val) = false ↔ r.val = site) ∧
    charge t cost r.val = (if r.val = site then extra else 0)

instance : Decidable (SingleCall t cost site extra) := by unfold SingleCall; infer_instance

/-- Elapsed time and child charge at offset `j` in a block starting at
`i ≤ site`. Suffix blocks starting after the BL are outside this formula. -/
theorem SingleCall.span (h : SingleCall t cost site extra) (left : i ≤ site)
    (bound : i + j < t.count) :
    CT0Timed.elapsed (charge t cost) i j = j + (if site < i+j then extra else 0) ∧
    charge t cost (i+j) = (if i+j = site then extra else 0) := by
  refine ⟨?_,(h ⟨_,bound⟩).2⟩
  induction j with
  | zero => simp [CT0Timed.elapsed,Nat.not_lt.mpr left]
  | succ j ih =>
    rw [CT0Timed.elapsed,ih (by omega),(h ⟨i+j,by omega⟩).2]
    dsimp only
    (repeat' split) <;> omega

theorem SingleCall.straight (h : SingleCall t cost site extra) {last : Nat}
    {ok : CT0Route.check t 0 last (last+1) = true}
    (v : (block c t cost 0 last (last+1) ok).visit a k y n) :
    k ≤ last ∧ a = k + (if site < k then extra else 0) ∧ y = k+1 ∧
    (ordinary (t.flow k) = false → k = site ∧ n = extra) := by
  have lt := ((block c t cost 0 last (last+1) ok).edge _ _ _ _ v).1
  obtain ⟨d,hd,rfl,rfl,rfl,rfl⟩ := v
  have ⟨ha,hn⟩ := h.span (Nat.zero_le _) lt
  simp only [Nat.zero_add,Nat.sub_zero] at *
  refine ⟨hd,ha,by unfold index; split <;> omega,?_⟩
  intro call
  have eq : d = site := (h ⟨d,lt⟩).1.mp call
  exact ⟨eq,hn.trans (ite_eq_left eq)⟩

variable {path : Path c t 0 t.count} {p : Payload}

/-- Check a finite list of eligible restorations. The execution proof must
still establish the actual restored values for each dynamic occurrence. -/
def Restores (L : Labels) (count : Nat) (sites : List (Nat × Nat)) :=
  ∀ k : Fin count, ∀ r : Fin 31, (L.restore k.val).testBit r.val = true →
    (k.val,r.val) ∈ sites

instance {count : Nat} {sites : List (Nat × Nat)} :
    Decidable (Restores L count sites) := by unfold Restores; infer_instance

theorem recovery {sites : List (Nat × Nat)} (ok : Restores L t.count sites)
    (inv : p.inv = reached P)
    (value : ∀ a k y n, path.visit a k y n → ∀ r : Fin 31, (k,r.val) ∈ sites →
      ∀ s, reached P (a+1) s → s.regs.gpr[r] = p.value (a+1) r) :
    p.holds L path = reached P := by
  funext b s
  apply propext
  refine ⟨fun h => inv ▸ h.1,fun h => ⟨by rw [inv]; exact h,?_⟩⟩
  rintro a k y n v rfl r bit
  exact value _ _ _ _ v r (ok ⟨k,(path.edge _ _ _ _ v).1⟩ r bit) s h

variable {E : Region.Env}

/-- Use a timed prefix from the real invocation and progress of the whole run. -/
theorem visitPrefix (det : OpStep.CodeDet E.code) (code : E.code (c.pc t k) (t.words k))
    (progress : ∀ u, reached P a u → ∃ v, UserCycle Rat fullInventory u v)
    (atState : ∀ b, P b → ∀ u, Trace a b u →
      ∃ (entry : BitVec 64) (A B : State → Prop),
        Timed a E entry (c.pc t k) A B ∧ Region.At E entry b ∧ A b ∧
        ImageAt c.sec (c.pc t) t.count (seeReset b) ∧ Setup c.r0 (seeReset u) ∧
        (B u → (rule (L.point (reached P) a k) (t.op k)).view c E u)) :
    Visit c t k (L.point (reached P) a k) (L.after t (reached P) a k y) := by
  constructor
  · rintro u ⟨b,h,r⟩
    obtain ⟨pc,A,B,body,atB,init,img,setup,view⟩ := atState b h u r
    exact ⟨E,b,a,pc,A,B,det,body,code,atB,init,img,r,setup,view⟩
  intro u hu
  obtain ⟨v,step⟩ := progress u hu
  refine ⟨v,step,?_⟩
  unfold Labels.after
  split <;> exact reached_up (P := P) (k := a) hu step

/-- Zero-length prefix at a cursor already established by a segment proof. -/
theorem visitCursor (det : OpStep.CodeDet E.code) (code : E.code (c.pc t k) (t.words k))
    (step : ∀ u, reached P a u → Region.At E (c.pc t k) u ∧ ∃ v, UserCycle Rat fullInventory u v)
    (machine : ∀ u, reached P a u →
      ImageAt c.sec (c.pc t) t.count (seeReset u) ∧ Setup c.r0 (seeReset u))
    (view : ∀ u, reached P a u → (rule (L.point (reached P) a k) (t.op k)).view c E u) :
    Visit c t k (L.point (reached P) a k) (L.after t (reached P) a k y) := by
  constructor
  · intro u hu
    have zero : Timed 0 E (c.pc t k) (c.pc t k) (fun _ => True) (fun _ => True) :=
      fun v h p => ⟨v,.zero _,.refl _ _,h,p⟩
    obtain ⟨img,setup⟩ := machine u hu
    exact ⟨E,u,0,_,_,_,det,zero,code,(step u hu).1,trivial,img,.zero _,setup,fun _ => view u hu⟩
  intro u hu
  obtain ⟨v,cycle⟩ := (step u hu).2
  refine ⟨v,cycle,?_⟩
  unfold Labels.after
  split <;> exact reached_up (P := P) (k := a) hu cycle

theorem destination (run : ∀ b, P b → ∃ (pc : BitVec 64) (A B : State → Prop),
    Timed n E pc c.ret A B ∧ Region.At E pc b ∧ A b) :
    ∀ u, reached P n u → u.regs._PC = c.ret := by
  rintro u ⟨b,h,r⟩
  obtain ⟨_,_,_,body,start,init⟩ := run b h
  obtain ⟨_,steps,_,last,_⟩ := body b start init
  cases same_run r steps
  exact last.1

private theorem pub {f g : Nat → Bool}
    (h : ∀ i : Fin 31, f i.val = true → g i.val = true) :
    ∀ l ∈ kernelPub g, l ∈ kernelPub f := by
  intro l hl
  obtain ⟨hm,hk⟩ := List.mem_filter.mp hl
  refine List.mem_filter.mpr ⟨hm,?_⟩
  cases l with
  | gpr i =>
    simp only [kernelKeep,Bool.not_eq_true'] at hk ⊢
    cases e : f i.val with
    | false => rfl
    | true => exact absurd (h i e) (by rw [hk]; decide)
  | _ => rfl

/-- Transport an existing child with a compatible public interface. Both masks
are checked on architectural GPRs. The two endpoint implications stay explicit. -/
theorem childTransport {u q : Point} {f g : Nat → Bool} {A B : State → Prop}
    {K : Schedule (kernelLLab f c.sec A) (kernelLLab g c.sec B)}
    (positive : 0 < K.steps)
    (enter : ∀ i : Fin 31, u.secret i.val = true → f i.val = true)
    (leave : ∀ i : Fin 31, g i.val = true → q.secret i.val = true)
    (before : ∀ s, u.holds s → A s) (after : ∀ s, B s → q.holds s) :
    Transport c u q K := by
  refine ⟨positive,?_,?_⟩
  · intro s t h
    exact ⟨⟨fun l hl => h.1.regs l (pub enter l hl),h.1.choice,h.1.occ,h.1.mem,
      trivial,trivial⟩,before s h.2.1,before t h.2.2⟩
  intro s t _ _ h
  exact ⟨⟨fun l hl => h.1.regs l (pub leave l hl),h.1.choice,h.1.occ,h.1.mem,
    trivial,trivial⟩,after s h.2.1,after t h.2.2⟩

abbrev During (c : Context) (t : Listing.Text) (L : Labels) (P : State → Prop)
    (a k y n : Nat) :=
  CT0Assembly.Certified (c.child t k) (L.callee k)
    (L.after t (reached P) a k y) (L.point (reached P) (a+(1+n)) y) n

def childAt (run : During c t L P a k y n)
    (enter : ∀ u, reached P (a+1) u → u.regs._PC = (c.child t k).pc (L.callee k) 0)
    (leave : ∀ u, reached P (a+(1+n)) u → u.regs._PC = c.pc t (k+1)) :
    CT0LabelPlan.Child c t k (L.callee k) (L.after t (reached P) a k y)
      (L.point (reached P) (a+(1+n)) y) n :=
  ⟨fun u hu => enter u (afterHolds hu),leave,run⟩

/-- Reuse the same static site across an arbitrary number of visits. The
continuation, elapsed time and duration remain indexed by each visit. -/
def SingleCall.data (one : SingleCall t cost site extra)
    (recovered : p.holds L path = reached P) (duration : path.cycles = n)
    (events : CT0Decode.Events) (done : ∀ u, reached P n u → u.regs._PC = c.ret)
    (visit : ∀ a k y m, path.visit a k y m →
      Visit c t k (L.point (reached P) a k) (L.after t (reached P) a k y))
    (call : ∀ a y m, path.visit a site y m →
      CT0LabelPlan.Child c t site (L.callee site) (L.after t (reached P) a site y)
        (L.point (reached P) (a+(1+m)) y) m) : Data L path p where
  events := events
  dest := by
    rw [recovered,duration,Context.pc,ite_eq_left rfl]
    exact done
  visit := by rw [recovered]; exact visit
  child := by
    rw [recovered]
    intro a k y m v h
    have eq : k = site := (one ⟨k,(path.edge _ _ _ _ v).1⟩).1.mp h
    subst k
    exact call a y m v

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Plan
end
