/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema
public import CertiFFI.Card.Interrupt.HostReads

/-! Follow one successful reference run of an effect program from a related
actual state. Register functions see the agreed locations only, with EL2 in control on both sides,
so both runs take the same branches and make the same calls. A call of the actual run may
end in an exception that the reference did not take. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

section
variable {ε σ α β : Type} {x : EStateM ε σ α} {f : α → EStateM ε σ β} {s t : σ}

theorem bindOk {b : β} (h : (x >>= f) s = .ok b t) :
    ∃ v s1, x s = .ok v s1 ∧ f v s1 = .ok b t := by
  change EStateM.bind x f s = _ at h
  unfold EStateM.bind at h
  split at h
  · rename_i v s1 eq
    exact ⟨v,s1,eq,h⟩
  · cases h

theorem bindEq {v : α} (h : x s = .ok v t) : (x >>= f) s = f v t := by
  change EStateM.bind x f s = _
  unfold EStateM.bind
  rw [h]

theorem bindErr {e : ε} (h : x s = .error e t) : (x >>= f) s = .error e t := by
  change EStateM.bind x f s = _
  unfold EStateM.bind
  rw [h]
end

/-- A value draw at a site. -/
def draw {α : Type} (site : Nat) (u : Undef α) : SailM α := do
  let l ← PreSail.occLabel site
  u.run l

theorem occMemory {site : Nat} {r r' : State} {l : ChoiceLabel}
    (h : (PreSail.occLabel site : SailM ChoiceLabel) r = .ok l r') : r'.mem = r.mem := by
  unfold PreSail.occLabel at h
  cases h
  rfl

theorem skipMemory : ∀ (ks : List Nat) {r r' : State},
    skipSites ks r = .ok () r' → r'.mem = r.mem := by
  intro ks
  induction ks with
  | nil => intro r r' h; cases h; rfl
  | cons k ks ih =>
    intro r r' h
    obtain ⟨l,s,eq,h⟩ := bindOk (x := (PreSail.occLabel k : SailM ChoiceLabel))
      (f := fun _ => skipSites ks) h
    exact (ih h).trans (occMemory eq)

/-- Obligations of the nodes. `Rel r a` relates the reference state to the
actual one. `Stop r s a e t` describes an actual exception at a call from `r`,
where `s` is the final reference state. Ordinary calls preserve actual memory. `okCall r c` may use facts of the
reference state at the call. Register updates stay within `W`. -/
structure Kit (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (R W : List Loc) (okCall : {α : Type} → State → Call α → Prop) : Prop where
  agree : ∀ r a, Rel r a → HostAgree R r.regs a.regs
  setRegs : ∀ (g : State → Regs → Regs) (fp : Footprint) (r a : State),
    (∀ s, fp.Frames (g s)) → (∀ l ∈ fp, l ∈ W) → Agree fp (g r r.regs) (g a a.regs) →
    Rel r a →
    Rel { r with regs := g r r.regs } { a with regs := g a a.regs }
  occ : ∀ (site : Nat) (r a : State) l r', Rel r a →
    (PreSail.occLabel site : SailM ChoiceLabel) r = .ok l r' →
    ∃ l' a', (PreSail.occLabel site : SailM ChoiceLabel) a = .ok l' a' ∧ Rel r' a'
  /-- The two sides may skip different draw sites. Only occurrence counters change. -/
  counters : ∀ r a r' a' : State, Rel r a → r'.regs = r.regs → r'.mem = r.mem →
    a'.regs = a.regs → a'.mem = a.mem → Rel r' a'
  call : ∀ {α : Type} (c : Call α) (r a : State) v r', okCall r c → Rel r a →
    c.run r = .ok v r' →
    (∃ a', c.run a = .ok v a' ∧ Rel r' a' ∧ a'.mem = a.mem) ∨
      ∃ e a', c.run a = .error (.User e) a' ∧ ∀ final, Stop r final a e a'

/-- The actual run ends normally in a related state, or an exception was
taken at a call made from related states. -/
def Ends (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (p : Prog) (r' a : State) : Prop :=
  (∃ a', p.run a = .ok () a' ∧ Rel r' a') ∨
    ∃ rm am e a', Rel rm am ∧ am.mem = a.mem ∧ p.run a = .error (.User e) a' ∧ Stop rm r' am e a'

/-- From reference states in `I`. -/
def Follows (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (I : State → Prop) (p : Prog) : Prop :=
  ∀ r a r', I r → Rel r a → p.run r = .ok () r' → Ends Rel Stop p r' a

/-- The program is handled from the reference states in `I`. Each node
moves the reference predicate along the reference run, so a call or an
unreachable branch is judged with the facts of the reference at that
point. A value draw has no general rule: the two runs need not draw the
same value. Such a node is closed by `escape` with its own proof. -/
inductive Fits (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (okCall : {α : Type} → State → Call α → Prop) : (State → Prop) → Prog → Prop where
  | done {I} : Fits Rel Stop okCall I .done
  | setRegs {I J g fp k} : (∀ r, I r → J { r with regs := g r r.regs }) →
      Fits Rel Stop okCall J k → Fits Rel Stop okCall I (.setRegs g fp k)
  | bump {I J site k} :
      (∀ r l r', I r → (PreSail.occLabel site : SailM ChoiceLabel) r = .ok l r' → J r') →
      Fits Rel Stop okCall J k → Fits Rel Stop okCall I (.bump site k)
  | skip {I J ks k} : (∀ r r', I r → skipSites (ks r.regs) r = .ok () r' → J r') →
      Fits Rel Stop okCall J k → Fits Rel Stop okCall I (.skip ks k)
  | peek {I α} {f : Regs → α} {k} : (∀ r, I r → Fits Rel Stop okCall I (k (f r.regs))) →
      Fits Rel Stop okCall I (.peek f k)
  | test {I c t e} : Fits Rel Stop okCall (fun r => I r ∧ c r = true) t →
      Fits Rel Stop okCall (fun r => I r ∧ c r = false) e →
      Fits Rel Stop okCall I (.test c t e)
  | call {I α} {J : α → State → Prop} {c : State → Call α} {k} :
      (∀ r, I r → okCall r (c r)) →
      (∀ r v r', I r → (c r).run r = .ok v r' → J v r') →
      (∀ v, Fits Rel Stop okCall (J v) (k v)) → Fits Rel Stop okCall I (.call c k)
  | raise {I e} : Fits Rel Stop okCall I (.raise e)
  | unreachable {I p} : (∀ r, ¬ I r) → Fits Rel Stop okCall I p
  | escape {I p} : Follows Rel Stop I p → Fits Rel Stop okCall I p

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R W : List Loc} {okCall : {α : Type} → State → Call α → Prop}

theorem skips (kit : Kit Rel Stop R W okCall) :
    ∀ (ks : List Nat) (r a r' : State), Rel r a → skipSites ks r = .ok () r' →
      ∃ a', skipSites ks a = .ok () a' ∧ Rel r' a' := by
  intro ks
  induction ks with
  | nil =>
    intro r a r' rel h
    cases h
    exact ⟨a,rfl,rel⟩
  | cons k ks ih =>
    intro r a r' rel h
    obtain ⟨l,s,eq,h⟩ := bindOk (x := (PreSail.occLabel k : SailM ChoiceLabel))
      (f := fun _ => skipSites ks) h
    obtain ⟨l',a1,eqa,rel1⟩ := kit.occ k r a l s rel eq
    obtain ⟨a',run,rel'⟩ := ih s a1 r' rel1 h
    exact ⟨a',(bindEq (f := fun _ => skipSites ks) eqa).trans run,rel'⟩

/-- Skipping draw sites always succeeds. -/
theorem skipRun : ∀ (ks : List Nat) (a : State), ∃ b, skipSites ks a = .ok () b := by
  intro ks
  induction ks with
  | nil => exact fun a => ⟨a,rfl⟩
  | cons k ks ih =>
    intro a
    have one : ∃ l b, (PreSail.occLabel k : SailM ChoiceLabel) a = .ok l b := by
      unfold PreSail.occLabel
      exact ⟨_,_,rfl⟩
    obtain ⟨_,b,eq⟩ := one
    obtain ⟨c,rest⟩ := ih b
    exact ⟨c,(bindEq (f := fun _ => skipSites ks) eq).trans rest⟩

theorem run (kit : Kit Rel Stop R W okCall) {I : State → Prop} {p : Prog}
    (fits : Fits Rel Stop okCall I p) :
    HostReads R p → p.FramesOK → p.Writes W → Follows Rel Stop I p := by
  induction fits with
  | done =>
    intro _ _ _ r a r' _ rel h
    cases h
    exact .inl ⟨a,rfl,rel⟩
  | @setRegs I J g fp k move _ ih =>
    intro reads frames writes r a r' inv rel h
    cases reads with | setRegs hg rk =>
    cases frames with | setRegs fr fk =>
    cases writes with | setRegs sub wk =>
    have ag := kit.agree r a rel
    have rel1 := kit.setRegs g fp r a fr sub (hg r a r.regs a.regs ag ag) rel
    exact ih rk fk wk _ _ r' (move r inv) rel1 h
  | @bump I J site k move _ ih =>
    intro reads frames writes r a r' inv rel h
    cases reads with | bump rk =>
    cases frames with | bump fk =>
    cases writes with | bump wk =>
    obtain ⟨l,s,eq,h⟩ := bindOk (x := (PreSail.occLabel site : SailM ChoiceLabel))
      (f := fun _ => k.run) h
    obtain ⟨l',a1,eqa,rel1⟩ := kit.occ site r a l s rel eq
    have step : (Prog.bump site k).run a = k.run a1 := bindEq (f := fun _ => k.run) eqa
    unfold Ends
    rw [step,← occMemory eqa]
    exact ih rk fk wk s a1 r' (move r l s inv eq) rel1 h
  | @skip I J ks k move _ ih =>
    intro reads frames writes r a r' inv rel h
    cases reads with | skip hks rk =>
    cases frames with | skip fk =>
    cases writes with | skip wk =>
    obtain ⟨u,s,eq,h⟩ := bindOk (x := skipSites (ks r.regs)) (f := fun _ => k.run) h
    obtain ⟨a1,eqa,rel1⟩ := skips kit _ r a s rel eq
    have step : (Prog.skip ks k).run a = k.run a1 := by
      change (skipSites (ks a.regs) >>= fun _ => k.run) a = _
      rw [← hks _ _ (kit.agree r a rel)]
      exact bindEq eqa
    unfold Ends
    rw [step,← skipMemory _ eqa]
    exact ih rk fk wk s a1 r' (move r s inv eq) rel1 h
  | @peek I α f k _ ih =>
    intro reads frames writes r a r' inv rel h
    cases reads with | peek hf rk =>
    cases frames with | peek fk =>
    cases writes with | peek wk =>
    have step : (Prog.peek f k).run a = (k (f r.regs)).run a := by
      change (k (f a.regs)).run a = _
      rw [hf _ _ (kit.agree r a rel)]
    unfold Ends
    rw [step]
    exact ih r inv (rk _) (fk _) (wk _) r a r' inv rel h
  | @test I c t e _ _ iht ihe =>
    intro reads frames writes r a r' inv rel h
    cases reads with | test hc r1 r2 =>
    cases frames with | test f1 f2 =>
    cases writes with | test w1 w2 =>
    have same := hc r a (kit.agree r a rel)
    by_cases cr : c r = true
    · have step : (Prog.test c t e).run a = t.run a := by
        change (if c a then t.run else e.run) a = _
        rw [← same,ite_eq_left cr]
      have h' : t.run r = .ok () r' := by
        change (if c r then t.run else e.run) r = _ at h
        rwa [ite_eq_left cr] at h
      unfold Ends
      rw [step]
      exact iht r1 f1 w1 r a r' ⟨inv,cr⟩ rel h'
    · have step : (Prog.test c t e).run a = e.run a := by
        change (if c a then t.run else e.run) a = _
        rw [← same,ite_eq_right cr]
      have h' : e.run r = .ok () r' := by
        change (if c r then t.run else e.run) r = _ at h
        rwa [ite_eq_right cr] at h
      unfold Ends
      rw [step]
      exact ihe r2 f2 w2 r a r' ⟨inv,Bool.eq_false_iff.mpr cr⟩ rel h'
  | @call I α J c k ok move _ ih =>
    intro reads frames writes r a r' inv rel h
    cases reads with | call hc rk =>
    cases frames with | call fk =>
    cases writes with | call wk =>
    have same := hc r a (kit.agree r a rel)
    obtain ⟨v,s,eq,h⟩ := bindOk (x := (c r).run) (f := fun v => (k v).run) h
    have shape : (Prog.call c k).run a = ((c r).run >>= fun v => (k v).run) a := by
      change ((c a).run >>= fun v => (k v).run) a = _
      rw [← same]
    rcases kit.call (c r) r a v s (ok r inv) rel eq with ⟨a1,eqa,rel1,mem⟩ | ⟨e,a1,eqa,stop⟩
    · unfold Ends
      rw [shape,bindEq eqa,← mem]
      exact ih v (rk v) (fk v) (wk v) s a1 r' (move r v s inv eq) rel1 h
    · exact .inr ⟨r,a,e,a1,rel,rfl,shape.trans (bindErr eqa),stop r'⟩
  | raise =>
    intro _ _ _ r a r' _ rel h
    cases h
  | unreachable no =>
    intro _ _ _ r a r' inv
    exact (no r inv).elim
  | escape follows =>
    intro _ _ _
    exact follows

end CertiFFI.Card.Interrupt.Replay
end
