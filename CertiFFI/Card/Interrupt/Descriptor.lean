/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.RegPair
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

/-- Only choice counters have moved since the two descriptors were formed. -/
structure Inputs (rm am : Memory) (ar : Regs) (r a : State) : Prop where
  left : r.mem = rm
  right : a.mem = am
  regs : a.regs = ar

def PairedAt (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (G : Regs → Prop) (rm am : Memory) (ar : Regs) (ref act : AccessDescriptor) {α : Type}
    (m : AccessDescriptor → Mem.Call α) : Prop :=
  ∀ (r a : State) v r', G r.regs → Inputs rm am ar r a → Rel r a → (m ref).run r = .ok v r' →
    (∃ a', (m act).run a = .ok v a' ∧ Rel r' a') ∨
      ∃ e a', (m act).run a = .error (.User e) a' ∧ Stop r r' a e a'

theorem Inputs.occ {rm am ar r a} (i : Inputs rm am ar r a)
    {site : Nat} {s b : State} {l k : ChoiceLabel}
    (x : (PreSail.occLabel site : SailM ChoiceLabel) r = .ok l s)
    (y : (PreSail.occLabel site : SailM ChoiceLabel) a = .ok k b) : Inputs rm am ar s b :=
  ⟨(occMemory x).trans i.left,(occMemory y).trans i.right,(occRegs y).trans i.regs⟩

theorem Inputs.skip {rm am ar r a} (i : Inputs rm am ar r a)
    {ks js : List Nat} {s b : State}
    (x : skipSites ks r = .ok () s)
    (y : skipSites js a = .ok () b) : Inputs rm am ar s b :=
  ⟨(skipMemory _ x).trans i.left,(skipMemory _ y).trans i.right,(skipRegs _ y).trans i.regs⟩

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R W : List Loc} {okCall : {α : Type} → State → Call α → Prop}

def TailStop (Stop : State → State → State → exception → State → Prop)
    (r s a : State) (e : exception) (t : State) : Prop :=
  ∀ final : State, final.mem = s.mem → Stop r final a e t

def PureTail (p : Prog) : Prop :=
  ∀ a : State, ∃ t, p.run a = .ok () t ∧ t.mem = a.mem

theorem body {U : List Loc} (kit : Kit Rel Stop R U okCall) {G : Regs → Prop}
    {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop} {post : Prog → Prop}
    {rm am : Memory} {ar : Regs} {ref act : AccessDescriptor}
    (paired : ∀ {α : Type} (m : AccessDescriptor → Mem.Call α), allow m →
      PairedAt Rel (TailStop Stop) G rm am ar ref act m)
    (pureTail : ∀ p, post p → PureTail p)
    (rest : ∀ p, post p → HostReads R p → p.FramesOK → p.Writes W →
      Follows Rel Stop (fun _ => True) p)
    {K : AccessDescriptor → Prog} (shape : DescriptorBody G @allow post K) :
    HostReads R (K act) → (K act).FramesOK → (K act).Writes W → ∀ r a r', G r.regs → Inputs rm am ar r a → Rel r a → (K ref).run r = .ok () r' →
      Ends Rel Stop (K act) r' a := by
  induction shape with
  | @bump site k _ ih =>
    intro reads frames writes r a r' g inp rel h
    cases reads with | bump rk =>
    cases frames with | bump fk =>
    cases writes with | bump wk =>
    obtain ⟨l,s,eq,h⟩ := bindOk (x := (PreSail.occLabel site : SailM ChoiceLabel))
      (f := fun _ => (k ref).run) h
    obtain ⟨l',a1,eqa,rel1⟩ := kit.occ site r a l s rel eq
    have step : (Prog.bump site (k act)).run a = (k act).run a1 :=
      bindEq (f := fun _ => (k act).run) eqa
    unfold Ends
    rw [step,← occMemory eqa]
    exact ih rk fk wk s a1 r' (by rw [occRegs eq]; exact g) (inp.occ eq eqa) rel1 h
  | @skip sites k _ ih =>
    intro reads frames writes r a r' g inp rel h
    cases reads with | skip hks rk =>
    cases frames with | skip fk =>
    cases writes with | skip wk =>
    obtain ⟨u,s,eq,h⟩ := bindOk (x := skipSites (sites r.regs)) (f := fun _ => (k ref).run) h
    obtain ⟨a1,eqa,rel1⟩ := skips kit _ r a s rel eq
    have step : (Prog.skip sites (k act)).run a = (k act).run a1 := by
      change (skipSites (sites a.regs) >>= fun _ => (k act).run) a = _
      rw [← hks _ _ (kit.agree r a rel)]
      exact bindEq eqa
    unfold Ends
    rw [step,← skipMemory _ eqa]
    exact ih rk fk wk s a1 r' (by rw [skipRegs _ eq]; exact g) (inp.skip eq eqa) rel1 h
  | @peek α f k _ ih =>
    intro reads frames writes r a r' g inp rel h
    cases reads with | peek hf rk =>
    cases frames with | peek fk =>
    cases writes with | peek wk =>
    have step : (Prog.peek f (k act)).run a = (k act (f r.regs)).run a := by
      change (k act (f a.regs)).run a = _
      rw [hf _ _ (kit.agree r a rel)]
    unfold Ends
    rw [step]
    exact ih r.regs g (rk _) (fk _) (wk _) r a r' g inp rel h
  | @test cond yes no _ _ ihy ihn =>
    intro reads frames writes r a r' g inp rel h
    cases reads with | test hc r1 r2 =>
    cases frames with | test f1 f2 =>
    cases writes with | test w1 w2 =>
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
      exact ihy r g cr r1 f1 w1 r a r' g inp rel h'
    · have step : (Prog.test cond (yes act) (no act)).run a = (no act).run a := by
        change (if cond a then (yes act).run else (no act).run) a = _
        rw [← same,ite_eq_right cr]
      have h' : (no ref).run r = .ok () r' := by
        change (if cond r then (yes ref).run else (no ref).run) r = _ at h
        rwa [ite_eq_right cr] at h
      unfold Ends
      rw [step]
      exact ihn r g (Bool.eq_false_iff.mpr cr) r2 f2 w2 r a r' g inp rel h'
  | @call α m k access next =>
    intro reads frames writes r a r' g inp rel h
    cases reads with | call _ rk =>
    cases frames with | call fk =>
    cases writes with | call wk =>
    obtain ⟨v,s,eq,h⟩ := bindOk (x := (Call.mem (m ref)).run) (f := fun v => (k v).run) h
    rcases paired m access r a v s g inp rel eq with ⟨a1,eqa,rel1⟩ | ⟨e,a1,eqa,stop⟩
    · have step : (Prog.call (fun _ => .mem (m act)) k).run a = (k v).run a1 :=
        bindEq (x := (Call.mem (m act)).run) (f := fun v => (k v).run) eqa
      unfold Ends
      rw [step]
      rcases rest _ (next v) (rk v) (fk v) (wk v) s a1 r' trivial rel1 h with good | bad
      · exact .inl good
      · obtain ⟨_,_,_,_,_,_,err,_⟩ := bad
        obtain ⟨_,ok,_⟩ := pureTail _ (next v) a1
        rw [ok] at err
        cases err
    · obtain ⟨z,ok,mem⟩ := pureTail _ (next v) s
      rw [h] at ok
      cases ok
      exact .inr ⟨r,a,e,a1,rel,rfl,
        bindErr (x := (Call.mem (m act)).run) (f := fun v => (k v).run) eqa,stop _ mem⟩

/-- A program without value draws and calls is followed from any reference
state. -/
theorem tail {p : Prog} (draws : p.ChoiceSites []) (calls : p.Calls []) :
    ∀ I : State → Prop, Fits Rel Stop okCall I p := by
  induction draws with
  | done => intro I; exact .done
  | setRegs _ ih =>
    intro I
    cases calls with | setRegs ck =>
    exact .setRegs (J := fun _ => True) (fun _ _ => trivial) (ih ck _)
  | bump _ ih =>
    intro I
    cases calls with | bump ck =>
    exact .bump (J := fun _ => True) (fun _ _ _ _ _ => trivial) (ih ck _)
  | skip _ ih =>
    intro I
    cases calls with | skip ck =>
    exact .skip (J := fun _ => True) (fun _ _ _ _ => trivial) (ih ck _)
  | peek _ ih =>
    intro I
    cases calls with | peek ck =>
    exact .peek fun r _ => ih _ (ck _) I
  | choose site _ _ => cases site
  | test _ _ iht ihe =>
    intro I
    cases calls with | test c1 c2 =>
    exact .test (iht c1 _) (ihe c2 _)
  | call _ ih =>
    intro I
    cases calls with | call kind ck =>
    exact .call (J := fun _ _ => False) (fun r _ => by cases kind r)
      (fun r _ _ _ _ => by cases kind r) (fun v => .unreachable fun _ no => no)
  | raise => intro I; exact .raise

/-- A drawn access descriptor. The actual run draws its own descriptor,
related to the reference one by `D`; the body is then run under both. -/
theorem chosen (kit : Kit Rel Stop R W okCall) {I : State → Prop} {G : Regs → Prop}
    {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop} {post : Prog → Prop}
    {D : AccessDescriptor → AccessDescriptor → Prop}
    {site : Nat} {u : Undef AccessDescriptor} {K : AccessDescriptor → Prog}
    (drawn : ∀ (r a : State) v s, I r → Rel r a → draw site u r = .ok v s →
      ∃ w a1, draw site u a = .ok w a1 ∧ Rel s a1 ∧ a1.mem = a.mem ∧ G s.regs ∧ D v w)
    (paired : ∀ v w, D v w → ∀ {α : Type} (m : AccessDescriptor → Mem.Call α), allow m →
      Paired Rel (TailStop Stop) G v w m)
    (pureTail : ∀ p, post p → PureTail p)
    (rest : ∀ p, post p → HostReads R p → p.FramesOK → p.Writes W →
      Follows Rel Stop (fun _ => True) p)
    (shape : DescriptorBody G @allow post K) (reads : HostReads R (.choose site u K))
    (frames : (Prog.choose site u K).FramesOK) (writes : (Prog.choose site u K).Writes W) :
    Follows Rel Stop I (.choose site u K) := by
  intro r a r' inv rel h
  have assoc : ∀ z : State, (Prog.choose site u K).run z =
      (draw site u >>= fun v => (K v).run) z := by
    intro z
    change (PreSail.occLabel site >>= fun l => u.run l >>= fun v => (K v).run) z =
      ((PreSail.occLabel site >>= fun l => u.run l) >>= fun v => (K v).run) z
    rw [bind_assoc]
  rw [assoc] at h
  obtain ⟨v,s,eq,h⟩ := bindOk h
  obtain ⟨w,a1,eqa,rel1,mem,g,d⟩ := drawn r a v s inv rel eq
  cases reads with | choose rk =>
  cases frames with | choose fk =>
  cases writes with | choose wk =>
  have step : (Prog.choose site u K).run a = (K w).run a1 := (assoc a).trans (bindEq eqa)
  unfold Ends
  rw [step,← mem]
  exact body kit (rm := s.mem) (am := a1.mem) (ar := a1.regs)
    (fun m ok r a val t g _ => paired v w d m ok r a val t g)
    pureTail rest shape (rk w) (fk w) (wk w) s a1 r' g ⟨rfl,rfl,rfl⟩ rel1 h

end CertiFFI.Card.Interrupt.Replay
end
