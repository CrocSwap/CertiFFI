/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema

/-! Follow one successful reference run of an effect program from a related
actual state. Register functions see the agreed locations only, so both runs
take the same branches and make the same calls. A call of the actual run may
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

/-- Obligations of the nodes. `Rel r a` relates the reference state to the
actual one. `Stop r s a e t` describes an actual exception at a call that
took the reference from `r` to `s`. -/
structure Kit (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (R : List Loc) (okCall : {α : Type} → Call α → Prop) : Prop where
  agree : ∀ r a, Rel r a → Agree R r.regs a.regs
  setRegs : ∀ (g : State → Regs → Regs) (fp : Footprint) (r a : State),
    (∀ s, fp.Frames (g s)) → Agree fp (g r r.regs) (g a a.regs) → Rel r a →
    Rel { r with regs := g r r.regs } { a with regs := g a a.regs }
  occ : ∀ (site : Nat) (r a : State) l r', Rel r a →
    (PreSail.occLabel site : SailM ChoiceLabel) r = .ok l r' →
    ∃ l' a', (PreSail.occLabel site : SailM ChoiceLabel) a = .ok l' a' ∧ Rel r' a'
  call : ∀ {α : Type} (c : Call α) (r a : State) v r', okCall c → Rel r a →
    c.run r = .ok v r' →
    (∃ a', c.run a = .ok v a' ∧ Rel r' a') ∨
      ∃ e a', c.run a = .error (.User e) a' ∧ Stop r r' a e a'

/-- The actual run ends normally in a related state, or an exception was
taken at a call made from related states. -/
def Ends (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (p : Prog) (r' a : State) : Prop :=
  (∃ a', p.run a = .ok () a' ∧ Rel r' a') ∨
    ∃ rm rn am e a', Rel rm am ∧ p.run a = .error (.User e) a' ∧ Stop rm rn am e a'

def Follows (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop) (p : Prog) : Prop :=
  ∀ r a r', Rel r a → p.run r = .ok () r' → Ends Rel Stop p r' a

/-- The calls are of the handled kinds. A value draw has no general rule:
the two runs need not draw the same value. Such a node, and a branch that
the reference cannot take, is closed by `escape` with its own proof, which
may use `Replay.run` on the shared continuation. -/
inductive Fits (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (okCall : {α : Type} → Call α → Prop) : Prog → Prop where
  | done : Fits Rel Stop okCall .done
  | setRegs {g fp k} : Fits Rel Stop okCall k → Fits Rel Stop okCall (.setRegs g fp k)
  | bump {site k} : Fits Rel Stop okCall k → Fits Rel Stop okCall (.bump site k)
  | skip {ks k} : Fits Rel Stop okCall k → Fits Rel Stop okCall (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, Fits Rel Stop okCall (k v)) →
      Fits Rel Stop okCall (.peek f k)
  | test {c t e} : Fits Rel Stop okCall t → Fits Rel Stop okCall e →
      Fits Rel Stop okCall (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ s, okCall (c s)) →
      (∀ v, Fits Rel Stop okCall (k v)) → Fits Rel Stop okCall (.call c k)
  | raise {e} : Fits Rel Stop okCall (.raise e)
  | escape {p} : Follows Rel Stop p → Fits Rel Stop okCall p

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → Call α → Prop}

theorem skips (kit : Kit Rel Stop R okCall) :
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

theorem run (kit : Kit Rel Stop R okCall) {p : Prog} (fits : Fits Rel Stop okCall p) :
    p.Reads R → p.FramesOK → Follows Rel Stop p := by
  induction fits with
  | done =>
    intro _ _ r a r' rel h
    cases h
    exact .inl ⟨a,rfl,rel⟩
  | @setRegs g fp k _ ih =>
    intro reads frames r a r' rel h
    cases reads with | setRegs hg rk =>
    cases frames with | setRegs fr fk =>
    have ag := kit.agree r a rel
    have rel1 := kit.setRegs g fp r a fr (hg r a r.regs a.regs ag ag) rel
    exact ih rk fk _ _ r' rel1 h
  | @bump site k _ ih =>
    intro reads frames r a r' rel h
    cases reads with | bump rk =>
    cases frames with | bump fk =>
    obtain ⟨l,s,eq,h⟩ := bindOk (x := (PreSail.occLabel site : SailM ChoiceLabel))
      (f := fun _ => k.run) h
    obtain ⟨l',a1,eqa,rel1⟩ := kit.occ site r a l s rel eq
    have step : (Prog.bump site k).run a = k.run a1 := bindEq (f := fun _ => k.run) eqa
    unfold Ends
    rw [step]
    exact ih rk fk s a1 r' rel1 h
  | @skip ks k _ ih =>
    intro reads frames r a r' rel h
    cases reads with | skip hks rk =>
    cases frames with | skip fk =>
    obtain ⟨u,s,eq,h⟩ := bindOk (x := skipSites (ks r.regs)) (f := fun _ => k.run) h
    obtain ⟨a1,eqa,rel1⟩ := skips kit _ r a s rel eq
    have step : (Prog.skip ks k).run a = k.run a1 := by
      change (skipSites (ks a.regs) >>= fun _ => k.run) a = _
      rw [← hks _ _ (kit.agree r a rel)]
      exact bindEq eqa
    unfold Ends
    rw [step]
    exact ih rk fk s a1 r' rel1 h
  | @peek α f k _ ih =>
    intro reads frames r a r' rel h
    cases reads with | peek hf rk =>
    cases frames with | peek fk =>
    have step : (Prog.peek f k).run a = (k (f r.regs)).run a := by
      change (k (f a.regs)).run a = _
      rw [hf _ _ (kit.agree r a rel)]
    unfold Ends
    rw [step]
    exact ih _ (rk _) (fk _) r a r' rel h
  | @test c t e _ _ iht ihe =>
    intro reads frames r a r' rel h
    cases reads with | test hc r1 r2 =>
    cases frames with | test f1 f2 =>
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
      exact iht r1 f1 r a r' rel h'
    · have step : (Prog.test c t e).run a = e.run a := by
        change (if c a then t.run else e.run) a = _
        rw [← same,ite_eq_right cr]
      have h' : e.run r = .ok () r' := by
        change (if c r then t.run else e.run) r = _ at h
        rwa [ite_eq_right cr] at h
      unfold Ends
      rw [step]
      exact ihe r2 f2 r a r' rel h'
  | @call α c k ok _ ih =>
    intro reads frames r a r' rel h
    cases reads with | call hc rk =>
    cases frames with | call fk =>
    have same := hc r a (kit.agree r a rel)
    obtain ⟨v,s,eq,h⟩ := bindOk (x := (c r).run) (f := fun v => (k v).run) h
    have shape : (Prog.call c k).run a = ((c r).run >>= fun v => (k v).run) a := by
      change ((c a).run >>= fun v => (k v).run) a = _
      rw [← same]
    rcases kit.call (c r) r a v s (ok r) rel eq with ⟨a1,eqa,rel1⟩ | ⟨e,a1,eqa,stop⟩
    · unfold Ends
      rw [shape,bindEq eqa]
      exact ih v (rk v) (fk v) s a1 r' rel1 h
    · exact .inr ⟨r,s,a,e,a1,rel,shape.trans (bindErr eqa),stop⟩
  | raise =>
    intro _ _ r a r' rel h
    cases h
  | escape follows =>
    intro _ _
    exact follows

end CertiFFI.Card.Interrupt.Replay
end
