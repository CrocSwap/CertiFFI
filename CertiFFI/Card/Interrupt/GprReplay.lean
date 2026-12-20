/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Descriptor
public import CertiFFI.Card.Interrupt.AccessProgram

/-! Independent draws at a GPR descriptor node. The peek after the
skip depends on the seed, so only the body after that peek is replayed
with the ordinary descriptor rule. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.Mem (accGPRProg accSites accGPR0)
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R W : List Loc} {okCall : {α : Type} → State → Call α → Prop}
  {G : Regs → Prop} {op : MemOp}
  {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}

/-- The two descriptor seeds and even the two register files may differ.
All that the replay consumes is a paired call for the computed descriptors. -/
def GprCalls (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (rm am : Memory) (rr ar : Regs) (op : MemOp)
    (allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop) : Prop :=
  (∀ r a, Rel r a → Register.SPESampleInFlight.get r.regs = false) ∧
  ∀ tc v w, ∀ {α : Type} (m : AccessDescriptor → Mem.Call α), allow m →
    PairedAt Rel (TailStop Stop) (fun x => x = rr) rm am ar
      (accGPR0 op false false tc v rr) (accGPR0 op false false tc w ar) m

def FromInputs (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (rm am : Memory) (rr ar : Regs) (p : Prog) : Prop :=
  ∀ r a r', r.regs = rr → Inputs rm am ar r a → Rel r a →
    p.run r = .ok () r' → Ends Rel Stop p r' a

variable {rm am : Memory} {rr ar : Regs}

theorem skipMem (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem pureRegisterTail {p : Prog} (post : RegisterTail p) : PureTail p := by
  obtain ⟨draws,calls,nr⟩ := post
  induction draws with
  | done => exact fun s => ⟨s,rfl,rfl⟩
  | setRegs _ ih =>
    cases calls with | setRegs ck =>
    cases nr with | setRegs n =>
    intro s
    rw [IsaWitness.Std.Prog.run_setRegs]
    exact ih ck n _
  | bump _ ih =>
    cases calls with | bump ck =>
    cases nr with | bump n =>
    intro s
    rw [IsaWitness.Std.Prog.run_bump]
    exact ih ck n _
  | skip _ ih =>
    rename_i sites _ _
    cases calls with | skip ck =>
    cases nr with | skip n =>
    intro s
    rw [IsaWitness.Std.Prog.run_skip]
    obtain ⟨t,run,mem⟩ := ih ck n (skipState (sites s.regs) s)
    exact ⟨t,run,mem.trans (skipMem _ _)⟩
  | peek _ ih =>
    cases calls with | peek ck =>
    cases nr with | peek n =>
    intro s
    rw [IsaWitness.Std.Prog.run_peek]
    exact ih _ (ck _) (n _) s
  | choose site _ _ => cases site
  | test _ _ l r =>
    cases calls with | test cl cr =>
    cases nr with | test nl nr =>
    intro s
    rw [IsaWitness.Std.Prog.run_test]
    split
    · exact l cl nl s
    · exact r cr nr s
  | call _ _ =>
    cases calls with | call kind _ => intro s; cases kind s
  | raise => cases nr

theorem followTail (kit : Kit Rel Stop R replayWrites okCall)
    (idle : ∀ r a, Rel r a → Register.SPESampleInFlight.get r.regs = false)
    {p : Prog} (post : AccessTail p) :
    p.Reads R → p.FramesOK → Follows Rel Stop (fun _ => True) p := by
  induction post with
  | spe =>
    intro reads _ r a t _ rel h
    cases reads with | test same _ _ =>
    have hr := idle r a rel
    have ha : Register.SPESampleInFlight.get a.regs = false :=
      (same r a (kit.agree _ _ rel)).symm.trans hr
    simp only [IsaWitness.Forms.Impl.LdstKit.speTail,IsaWitness.Std.Prog.run_test,hr,
      Bool.false_eq_true,↓reduceIte,IsaWitness.Std.Prog.run_done] at h
    cases h
    exact .inl ⟨a,by simp only [IsaWitness.Forms.Impl.LdstKit.speTail,
      IsaWitness.Std.Prog.run_test,ha,Bool.false_eq_true,↓reduceIte,IsaWitness.Std.Prog.run_done],rel⟩
  | @set k g fp _ sub ih =>
    intro reads frames r a r' _ rel h
    cases reads with | setRegs hg rk =>
    cases frames with | setRegs fr fk =>
    have ag := kit.agree r a rel
    have rel1 := kit.setRegs g fp r a fr sub (hg r a r.regs a.regs ag ag) rel
    exact ih rk fk _ _ r' trivial rel1 h
  | @bump site k _ ih =>
    intro reads frames r a r' _ rel h
    cases reads with | bump rk =>
    cases frames with | bump fk =>
    obtain ⟨l,s,eq,h⟩ := bindOk (x := (PreSail.occLabel site : SailM ChoiceLabel))
      (f := fun _ => k.run) h
    obtain ⟨l',a1,eqa,rel1⟩ := kit.occ site r a l s rel eq
    have step : (Prog.bump site k).run a = k.run a1 := bindEq (f := fun _ => k.run) eqa
    unfold Ends
    rw [step,← occMemory eqa]
    exact ih rk fk s a1 r' trivial rel1 h
  | @skip ks k _ ih =>
    intro reads frames r a r' _ rel h
    cases reads with | skip hks rk =>
    cases frames with | skip fk =>
    obtain ⟨u,s,eq,h⟩ := bindOk (x := skipSites (ks r.regs)) (f := fun _ => k.run) h
    obtain ⟨a1,eqa,rel1⟩ := skips kit _ r a s rel eq
    have step : (Prog.skip ks k).run a = k.run a1 := by
      change (skipSites (ks a.regs) >>= fun _ => k.run) a = _
      rw [← hks _ _ (kit.agree r a rel)]
      exact bindEq eqa
    unfold Ends
    rw [step,← skipMemory _ eqa]
    exact ih rk fk s a1 r' trivial rel1 h
  | @peek α f k _ ih =>
    intro reads frames r a r' _ rel h
    cases reads with | peek hf rk =>
    cases frames with | peek fk =>
    have step : (Prog.peek f k).run a = (k (f r.regs)).run a := by
      change (k (f a.regs)).run a = _
      rw [hf _ _ (kit.agree r a rel)]
    unfold Ends
    rw [step]
    exact ih _ (rk _) (fk _) r a r' trivial rel h

theorem gpr (kit : Kit Rel Stop R replayWrites okCall) (calls : GprCalls Rel Stop rm am rr ar op @allow)
    {tc : Bool} {k : AccessDescriptor → Prog} (shape : DescriptorBody (fun x => x = rr) @allow AccessTail k)
    (rd : (accGPRProg op false false tc k).Reads R)
    (fr : (accGPRProg op false false tc k).FramesOK)
    (wr : (accGPRProg op false false tc k).Writes accessWrites)
    (safe : (accGPRProg op false false tc k).DrawsSafe) :
    FromInputs Rel Stop rm am rr ar (accGPRProg op false false tc k) := by
  intro r a r' good inp rel run
  let u := Undef.model ModelGen.AccessDescriptor
  let prep := fun v => Prog.skip accSites (.peek (accGPR0 op false false tc v) k)
  have pureDraw : u.Pure := safe.1
  have eq (z : State) : (accGPRProg op false false tc k).run z =
      (PreSail.occLabel 769 >>= fun l => u.run l >>= fun v => (prep v).run) z := rfl
  rw [eq] at run
  obtain ⟨l,s,occ,run⟩ := bindOk run
  obtain ⟨la,b,occA,rel1⟩ := kit.occ _ _ _ _ _ rel occ
  obtain ⟨v,hv⟩ := pureDraw l s
  obtain ⟨w,hw⟩ := pureDraw la b
  rw [bindEq hv] at run
  cases rd with | choose rd =>
  cases fr with | choose fr =>
  cases wr with | choose wr =>
  cases rd w with | skip agree rd =>
  cases fr w with | skip fr =>
  cases wr w with | skip wr =>
  cases rd with | peek _ rd =>
  cases fr with | peek fr =>
  cases wr with | peek wr =>
  obtain ⟨_,x,sk,run⟩ := bindOk (x := skipSites (accSites s.regs))
    (f := fun _ => (Prog.peek (accGPR0 op false false tc v) k).run) run
  obtain ⟨y,skA,rel2⟩ := skips kit _ s b x rel1 sk
  rw [agree _ _ (kit.agree _ _ rel1)] at skA
  have gx : x.regs = rr := by rw [skipRegs _ sk,occRegs occ]; exact good
  have actual : (accGPRProg op false false tc k).run a =
      (k (accGPR0 op false false tc w y.regs)).run y := by
    rw [eq,bindEq occA,bindEq hw]
    exact bindEq (f := fun _ => (Prog.peek (accGPR0 op false false tc w) k).run) skA
  unfold Ends
  rw [actual,← occMemory occA,← skipMemory _ skA]
  have i := (inp.occ occ occA).skip sk skA
  refine body kit (ref := accGPR0 op false false tc v x.regs)
    (act := accGPR0 op false false tc w y.regs) ?_
    (fun _ h => pureRegisterTail h.reg)
    (fun _ h rd fr _ => followTail kit calls.1 h rd fr)
    shape (rd _) (fr _) (wr _) x y r' gx i rel2 run
  rw [gx,i.regs]
  exact calls.2 tc v w

theorem FromInputs.bump (kit : Kit Rel Stop R W okCall) {site : Nat} {p : Prog}
    (h : FromInputs Rel Stop rm am rr ar p) :
    FromInputs Rel Stop rm am rr ar (.bump site p) := by
  intro r a t g inp rel run
  obtain ⟨l,s,eq,run⟩ := bindOk (x := (PreSail.occLabel site : SailM ChoiceLabel))
    (f := fun _ => p.run) run
  obtain ⟨l',a1,eqa,rel1⟩ := kit.occ site r a l s rel eq
  have step : (Prog.bump site p).run a = p.run a1 := bindEq (f := fun _ => p.run) eqa
  unfold Ends
  rw [step,← occMemory eqa]
  exact h s a1 t ((occRegs eq).trans g) (inp.occ eq eqa) rel1 run

theorem fitsAccess (kit : Kit Rel Stop R replayWrites okCall) (calls : GprCalls Rel Stop rm am rr ar op @allow)
    {p : Prog} (shape : AccessProgram (fun x => x = rr) @allow op p) :
    p.Reads R → p.FramesOK → p.Writes accessWrites → p.DrawsSafe →
    FromInputs Rel Stop rm am rr ar p := by
  induction shape with
  | bump _ ih =>
    intro rd fr wr safe
    cases rd with | bump rd =>
    cases fr with | bump fr =>
    cases wr with | bump wr =>
    exact FromInputs.bump kit (ih rd fr wr safe)
  | @peek α f k _ ih =>
    intro rd fr wr safe
    cases rd with | peek hf rd =>
    cases fr with | peek fr =>
    cases wr with | peek wr =>
    intro r a t g inp rel run
    have step : (Prog.peek f k).run a = (k (f r.regs)).run a := by
      change (k (f a.regs)).run a = _
      rw [hf _ _ (kit.agree r a rel)]
    unfold Ends
    rw [step]
    exact ih r.regs g (rd _) (fr _) (wr _) (safe _) r a t g inp rel run
  | descriptor shape =>
    intro rd fr wr safe
    exact gpr kit calls shape rd fr wr safe

end CertiFFI.Card.Interrupt.Replay
end
