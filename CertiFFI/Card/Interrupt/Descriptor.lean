/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Replay
public import CertiFFI.Card.Interrupt.DescriptorBody

/-! Run a descriptor body under two access descriptors. The reference and
the actual run draw their descriptors independently. They meet again in the
continuation of the memory call. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

theorem occRegs {site : Nat} {r r' : State} {l : ChoiceLabel}
    (h : (PreSail.occLabel site : SailM ChoiceLabel) r = .ok l r') : r'.regs = r.regs := by
  unfold PreSail.occLabel at h
  cases h
  rfl

theorem skipRegs : ∀ (ks : List Nat) {r r' : State},
    skipSites ks r = .ok () r' → r'.regs = r.regs := by
  intro ks
  induction ks with
  | nil => intro r r' h; cases h; rfl
  | cons k ks ih =>
    intro r r' h
    obtain ⟨l,s,eq,h⟩ := bindOk (x := (PreSail.occLabel k : SailM ChoiceLabel))
      (f := fun _ => skipSites ks) h
    exact (ih h).trans (occRegs eq)

/-- The memory call under two descriptors, from reference registers in `G`. -/
def Paired (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (G : Regs → Prop) (ref act : AccessDescriptor) {α : Type}
    (m : AccessDescriptor → Mem.Call α) : Prop :=
  ∀ (r a : State) v r', G r.regs → Rel r a → (m ref).run r = .ok v r' →
    (∃ a', (m act).run a = .ok v a' ∧ Rel r' a') ∨
      ∃ e a', (m act).run a = .error (.User e) a' ∧ Stop r r' a e a'

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R W : List Loc} {okCall : {α : Type} → State → Call α → Prop}

theorem body (kit : Kit Rel Stop R W okCall) {G : Regs → Prop}
    {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop} {post : Prog → Prop}
    {ref act : AccessDescriptor}
    (paired : ∀ {α : Type} (m : AccessDescriptor → Mem.Call α), allow m →
      Paired Rel Stop G ref act m)
    (rest : ∀ p, post p → Follows Rel Stop (fun _ => True) p)
    {K : AccessDescriptor → Prog} (shape : DescriptorBody G @allow post K) :
    (K act).Reads R → ∀ r a r', G r.regs → Rel r a → (K ref).run r = .ok () r' →
      Ends Rel Stop (K act) r' a := by
  induction shape with
  | @bump site k _ ih =>
    intro reads r a r' g rel h
    cases reads with | bump rk =>
    obtain ⟨l,s,eq,h⟩ := bindOk (x := (PreSail.occLabel site : SailM ChoiceLabel))
      (f := fun _ => (k ref).run) h
    obtain ⟨l',a1,eqa,rel1⟩ := kit.occ site r a l s rel eq
    have step : (Prog.bump site (k act)).run a = (k act).run a1 :=
      bindEq (f := fun _ => (k act).run) eqa
    unfold Ends
    rw [step]
    exact ih rk s a1 r' (by rw [occRegs eq]; exact g) rel1 h
  | @skip sites k _ ih =>
    intro reads r a r' g rel h
    cases reads with | skip hks rk =>
    obtain ⟨u,s,eq,h⟩ := bindOk (x := skipSites (sites r.regs)) (f := fun _ => (k ref).run) h
    obtain ⟨a1,eqa,rel1⟩ := skips kit _ r a s rel eq
    have step : (Prog.skip sites (k act)).run a = (k act).run a1 := by
      change (skipSites (sites a.regs) >>= fun _ => (k act).run) a = _
      rw [← hks _ _ (kit.agree r a rel)]
      exact bindEq eqa
    unfold Ends
    rw [step]
    exact ih rk s a1 r' (by rw [skipRegs _ eq]; exact g) rel1 h
  | @peek α f k _ ih =>
    intro reads r a r' g rel h
    cases reads with | peek hf rk =>
    have step : (Prog.peek f (k act)).run a = (k act (f r.regs)).run a := by
      change (k act (f a.regs)).run a = _
      rw [hf _ _ (kit.agree r a rel)]
    unfold Ends
    rw [step]
    exact ih r.regs g (rk _) r a r' g rel h
  | @test cond yes no _ _ ihy ihn =>
    intro reads r a r' g rel h
    cases reads with | test hc r1 r2 =>
    have same := hc r a (kit.agree r a rel)
    by_cases cr : cond r = true
    · have step : (Prog.test cond (yes act) (no act)).run a = (yes act).run a := by
        change (if cond a then (yes act).run else (no act).run) a = _
        rw [← same,ite_eq_left cr]
      have h' : (yes ref).run r = .ok () r' := by
        change (if cond r then (yes ref).run else (no ref).run) r = _ at h
        rwa [ite_eq_left cr] at h
      unfold Ends
      rw [step]
      exact ihy r g cr r1 r a r' g rel h'
    · have step : (Prog.test cond (yes act) (no act)).run a = (no act).run a := by
        change (if cond a then (yes act).run else (no act).run) a = _
        rw [← same,ite_eq_right cr]
      have h' : (no ref).run r = .ok () r' := by
        change (if cond r then (yes ref).run else (no ref).run) r = _ at h
        rwa [ite_eq_right cr] at h
      unfold Ends
      rw [step]
      exact ihn r g (Bool.eq_false_iff.mpr cr) r2 r a r' g rel h'
  | @call α m k access next =>
    intro reads r a r' g rel h
    obtain ⟨v,s,eq,h⟩ := bindOk (x := (Call.mem (m ref)).run) (f := fun v => (k v).run) h
    rcases paired m access r a v s g rel eq with ⟨a1,eqa,rel1⟩ | ⟨e,a1,eqa,stop⟩
    · have step : (Prog.call (fun _ => .mem (m act)) k).run a = (k v).run a1 :=
        bindEq (x := (Call.mem (m act)).run) (f := fun v => (k v).run) eqa
      unfold Ends
      rw [step]
      exact rest _ (next v) s a1 r' trivial rel1 h
    · exact .inr ⟨r,s,a,e,a1,rel,
        bindErr (x := (Call.mem (m act)).run) (f := fun v => (k v).run) eqa,stop⟩

end CertiFFI.Card.Interrupt.Replay
end
