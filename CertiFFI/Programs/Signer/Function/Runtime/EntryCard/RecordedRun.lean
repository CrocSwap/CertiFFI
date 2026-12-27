/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Joint
public import CertiFFI.Card.Replayed.Cycle
public import CertiFFI.Card.Interrupt.Entry.LiveForm
import CertiFFI.Card.Interrupt.Entry.ReferenceFetch
import CertiFFI.Card.Bridge.Release.Export.TwoRunSeeReset

/-! Machines whose user cycles are recorded Sail cycles. Kernel edges are a
parameter, so an interrupted run uses the same construction. The comparator's
uninterrupted return is a path of such a machine. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealHardware IsaWitness.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Replayed (Recorded)
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000

/-- User edges carry a recorded cycle between the edge's two states. Kernel
edges are those of `atomic`. -/
def recordedSys (main : Nat) (atomic : Edge) : RealSys where
  step k st o l :=
    (∃ c, o.1 = some c ∧ user main k st o.2 l ∧ c.start = st.pre ∧ c.post = st.post ∧
      st.post.mem = replayWrites c.trace.log c.trace.mem ∧ Recorded Rat True c) ∨
    (o.1 = none ∧ atomic k st o.2 l)

variable {r : LaunchRecord} {s : State} {k l : LinuxK} {st : _root_.OSWitness.Machine.RunStep} {atomic : Edge}
  {P : VA → Prop} {D : DeploymentConstraints r.os} {controls : State → Prop}

/-- Any completed user step from a configured state is an edge of the machine. -/
theorem recordedStep (facts : CoreFacts s.regs) (step : user r.main k st .user l)
    (cfg : entryConfig r P (MachineProfile s) k st.pre)
    (fetch : FetchNoGIC.FetchOffGIC st.pre) :
    ∃ c, (recordedSys r.main atomic).step k st (some c, .user) l := by
  have whole := step
  obtain ⟨_,_,_,_,_,cy,el,_⟩ := step
  unfold entryConfig EntryY.Config at cfg
  rw [ite_eq_left el] at cfg
  obtain ⟨⟨base,profile⟩,access⟩ := cfg
  have disj : WalkDisj.ReadDescDisj st.pre := by
    intro x y d pa tr read
    have lo := profile.replay.2.2.1.low (v := x) (p := pa) (.inl read)
    exact access.tables x pa lo (.inl read) y d tr ⟨false,true,false,true⟩
  obtain ⟨c,start,post,mem,rec⟩ :=
    CertiFFI.Card.Replayed.cycle cy base (profile.origins facts base) disj fetch True
  exact ⟨c,.inl ⟨c,rfl,whole,start,post,mem,rec⟩⟩

/-- The clauses of a physical interface, for any declared memory and controls. -/
structure Machine (r : LaunchRecord) (D : DeploymentConstraints r.os) (P : VA → Prop)
    (controls : State → Prop) (M : RealSys) (C : ChipMemConfig) : Prop where
  shape : AdequateShape r.main M
  isa : AdequateIsa Rat M
  labels : ∀ k st c src l, M.step k st (some c,src) l → src = .user
  c2 : RealC2 M C
  single : ∀ k st c src l, M.step k st (some c,src) l → c.trace.singleThreaded
  y : ∀ k st src l, M.step k st (none,src) l →
    EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main (TagClosed P) controls k st src l

/-- The recorded machine has every clause once its kernel edges have theirs. This shows that the
clauses can hold together. `single` holds because `recordedSys` sets that field to `True`; for a
real machine it stays a premise. -/
theorem recordedMachine (C : ChipMemConfig)
    (y : ∀ k st src l, atomic k st src l →
      EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main (TagClosed P) controls k st src l) :
    Machine r D P controls (recordedSys r.main atomic) C where
  shape := by
    rintro k st c src l (⟨_,eq,⟨_,main,kind,env,same,_,pre,post⟩,start,last,mem,_⟩ | ⟨no,_⟩)
    · cases eq
      refine ⟨main,kind,env,?_,pre,post,same.symm⟩
      unfold OSWitness.Standard.V1ProcessFrame.Label
      rw [kind]
      refine ⟨c,rfl,start.symm,?_⟩
      rw [last, ← mem]
    · cases no
  isa := by
    rintro k st c src l (⟨_,eq,_,_,_,_,rec⟩ | ⟨no,_⟩)
    · cases eq
      exact ⟨_,rec.2.1,rec.2.2.1⟩
    · cases no
  labels := by
    rintro k st c src l (⟨_,_,step,_⟩ | ⟨no,_⟩)
    · exact step.1
    · cases no
  c2 := by
    have all := CertiFFI.Card.Replayed.conforms (real := Rat) (single := True) C
      (fun c => ∃ k st src l, (recordedSys r.main atomic).step k st (some c,src) l) (by
        rintro c ⟨k,st,src,l,(⟨_,eq,_,_,_,_,rec⟩ | ⟨no,_⟩)⟩
        · cases eq; exact rec
        · cases no)
    rintro tr ⟨k,st,c,src,l,step,eq⟩
    exact all tr ⟨c,⟨k,st,src,l,step⟩,eq⟩
  single := by
    rintro k st c src l (⟨_,eq,_,_,_,_,rec⟩ | ⟨no,_⟩)
    · cases eq
      exact rec.1.symm ▸ trivial
    · cases no
  y := by
    rintro k st src l (⟨_,eq,_⟩ | ⟨_,step⟩)
    · cases eq
    · exact y _ _ _ _ step

/-- The signer's physical interface. -/
theorem recordedPhysical (D : DeploymentConstraints r.os) (C : ChipMemConfig)
    (y : ∀ k st src l, atomic k st src l →
      EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main
        (TagClosed (SignerFootprint r)) (entryControls (MachineProfile s)) k st src l) :
    Physical r D (recordedSys r.main atomic) C s :=
  have m := recordedMachine C y
  ⟨m.shape,m.isa,m.labels,m.c2,m.single,m.y⟩

/-- An uninterrupted run in the supported fragment is a path of the machine. -/
theorem recordedPath {t : State} {xs : List _root_.OSWitness.Machine.RunStep} {ks : List LinuxK} {os : List Source}
    {k l : LinuxK} {u : State} (facts : CoreFacts s.regs)
    (path : PathOf (user r.main) k u xs ks os l t)
    (init : entryConfig r P (MachineProfile s) k u)
    (all : Supported P
      (entryConfig r P (MachineProfile s)) k xs) :
    ∃ ls, PathOf (recordedSys r.main atomic).step k u xs ks ls l t ∧ ls.map (·.2) = os := by
  induction path with
  | nil => exact ⟨[],.nil _ _,rfl⟩
  | @cons k k' _ _ _ st o rest ks _ eq step _ ih =>
    have base : entryConfig r P (MachineProfile s) k st.pre := eq.symm ▸ init
    have whole := step
    obtain ⟨rfl,_,_,_,rfl,cy,el,last⟩ := step
    have same : Same P k st.pre k st.pre := ⟨rfl,fun _ _ => rfl⟩
    have supply := all st (.head _)
    have fetch := supply.fetch base k st base (.inl rfl) same.near el
    have next := (supply.cycle base k st base (.inl rfl) same.near cy el last).2.2
    obtain ⟨c,edge⟩ := recordedStep (atomic := atomic) facts whole base fetch
    obtain ⟨ls,tail,labels⟩ := ih next (fun p h => all p (.tail _ h))
    exact ⟨_,.cons eq edge tail,by simp [labels]⟩

theorem RowEvidence.atFetch {P : VA → Prop} {p : _root_.OSWitness.Machine.RunStep} {w : BitVec 32}
    (ev : RowEvidence P p w) : NoResidual.AtFetch p.pre := by
  obtain ⟨c,acc,h,_⟩ := ev.fetch
  refine ⟨c,acc,?_,(IsaWitness.Release.Export.TwoRunSeeReset.ifetchAcc_seeReset p.pre).symm.trans
    h.hacc,h.noResidual⟩
  apply (IsaWitness.Release.Export.TwoRunSeeReset.cfgAt_seeReset p.pre p.pre.regs._PC).symm.trans
  cases h.tr with
  | mapped h _ _ => exact h.cfg
  | fault _ _ h _ _ => exact h.cfg

private theorem stuck {n : Nat} {k l : LinuxK} {u t : State} {xs : List _root_.OSWitness.Machine.RunStep}
    {ks : List LinuxK} {os : List Source} (path : PathOf (user n) k u xs ks os l t)
    (loop : SailCycleV42 Rat u u) : t = u := by
  induction path with
  | nil => rfl
  | cons eq step _ ih =>
    subst eq
    have cy := step.2.2.2.2.2.1
    have same := cy
    have base := loop
    unfold SailCycleV42 at base same
    rw [base] at same
    injection same with _ same
    rw [← same] at ih
    exact ih loop

private theorem moves {n : Nat} {k l : LinuxK} {u t : State} {xs : List _root_.OSWitness.Machine.RunStep}
    {ks : List LinuxK} {os : List Source} (path : PathOf (user n) k u xs ks os l t) :
    ∀ p ∈ xs, p.post = p.pre → t = p.pre := by
  induction path with
  | nil => simp
  | cons eq step rest ih =>
    intro p mem same
    rcases List.mem_cons.mp mem with rfl | mem
    · have cy := step.2.2.2.2.2.1
      have loop : SailCycleV42 Rat p.post p.post := by
        conv => lhs; rw [same]
        exact cy
      exact (stuck rest loop).trans same
    · exact ih p mem same

private theorem visited {P : VA → Prop} {cfg : LinuxK → State → Prop} {n : Nat}
    {k l : LinuxK} {u t : State} {xs : List _root_.OSWitness.Machine.RunStep} {ks : List LinuxK} {os : List Source}
    (path : PathOf (user n) k u xs ks os l t)
    (init : cfg k u) (all : Supported P cfg k xs) : ∀ p ∈ xs, cfg k p.pre := by
  induction path with
  | nil => simp
  | @cons k _ _ _ _ st _ _ _ _ eq step _ ih =>
    obtain ⟨_,_,_,_,rfl,cy,el,last⟩ := step
    have base : cfg k st.pre := eq.symm ▸ init
    have same : Same P k st.pre k st.pre := ⟨rfl,fun _ _ => rfl⟩
    have next := ((all st (.head _)).cycle base k st base (.inl rfl) same.near cy el last).2.2
    intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact base
    · exact ih next (fun p h => all p (.tail _ h)) p mem

private theorem pathStep {n : Nat} {k l : LinuxK} {u t : State} {xs : List _root_.OSWitness.Machine.RunStep}
    {ks : List LinuxK} {os : List Source} (path : PathOf (user n) k u xs ks os l t) :
    ∀ p ∈ xs, ∃ a b o, user n a p o b := by
  induction path with
  | nil => simp
  | cons _ step _ ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,_,_,step⟩
    · exact ih p mem

/-- Every fetch of the uninterrupted comparator run is free of translation
choices the architecture leaves open. -/
theorem comparatorFetches {e : LArgs} (x : XL r e k s) (facts : CoreFacts s.regs)
    (access : InitialAccess r k s) {t : State} {xs : List _root_.OSWitness.Machine.RunStep} {ks : List LinuxK}
    {os : List Source} (path : PathOf (user r.main) k s xs ks os k t)
    (done : CardReturned e.ret t) (first : ∀ p ∈ xs, ¬ CardReturned e.ret p.pre) :
    ∀ p ∈ xs, NoResidual.AtFetch p.pre := by
  have initial := x.initial facts access
  have base := visited path initial.1 ((coverage_iff_supported path done first).mp initial.2)
  intro p mem
  let cfg : LinuxK → State → Prop := fun l u =>
    entryConfig r (SignerFootprint r) (MachineProfile s) l u ∧
      (u = p.pre ∨ NoResidual.AtFetch p.pre)
  have cover : Coverage r.main (SignerFootprint r) cfg k s e.ret := by
    apply x.coverageOfFull
    intro q w ev row _ pre l u valid clean start el
    obtain ⟨off,out⟩ :=
      liveForm (tid := r.tidOf r.main) ev row facts pre.1 l u valid.1 clean start el
    have got : NoResidual.AtFetch p.pre := by
      rcases valid.2 with at_ | got
      · rcases clean with same | got
        · rw [← at_, same]; exact RowEvidence.atFetch ev
        · rw [← at_]; exact got
      · exact got
    refine ⟨off,fun t cy => ?_⟩
    have res := out t cy
    unfold Outcome at res ⊢
    split at res
    · rename_i user
      rw [ite_eq_left user]
      exact ⟨res.1,res.2,.inr got⟩
    · rename_i away
      rw [ite_eq_right away]
      exact res
  have supply := (coverage_iff_supported path done first).mp cover p mem
  obtain ⟨_,_,_,_,_,_,_,_,cy,el,last⟩ := pathStep path p mem
  have same : Same (SignerFootprint r) k p.pre k p.pre := ⟨rfl,fun _ _ => rfl⟩
  have init : cfg k p.pre := ⟨base p mem,.inl rfl⟩
  rcases (supply.cycle init k p init (.inl rfl) same.near cy el last).2.2.2 with eq | got
  · exact absurd (moves path p mem eq ▸ done) (first p mem)
  · exact got

/-- From every entry state, on every core, the comparator returns on the
machine. The kernel edges are arbitrary and the machine does not mention the
entry state, so this run can follow interruptions at the entry. -/
theorem comparatorReturns {e : LArgs} (atomic : Edge) (x : XL r e k s)
    (facts : CoreFacts s.regs)
    (access : InitialAccess r k s) :
    ∃ xs ks os t, PathOf (recordedSys r.main atomic).step k s xs ks os k t ∧
      xs ≠ [] ∧ xs.length ≤ 35 ∧ (∀ o ∈ os, o.2 = .user) ∧
      (∀ st ∈ xs, NoResidual.AtFetch st.pre) ∧ CardReturned e.ret t ∧
      (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧
      resultFrame r k s (SignerFootprint r) 0
        (fun v => v = (e.a.lessThanBit e.b).toBitVec) k t := by
  obtain ⟨xs,ks,os,t,path,len,done,first,out,_⟩ := lessThanBit r e k s x
  have initial := x.initial facts access
  have all := (coverage_iff_supported path done first).mp initial.2
  obtain ⟨ls,real,labels⟩ := recordedPath (atomic := atomic) facts path initial.1 all
  have users : ∀ {k u xs ks os l t}, PathOf (user r.main) k u xs ks os l t →
      ∀ o ∈ os, o = .user := by
    intro k u xs ks os l t p
    induction p with
    | nil => simp
    | cons _ step _ ih =>
      intro o h
      rcases List.mem_cons.mp h with rfl | h
      · exact step.1
      · exact ih o h
  refine ⟨xs,ks,ls,t,real,?_,len,?_,
    comparatorFetches x facts access path done first,done,first,out⟩
  · rintro rfl
    cases path
    have pc := (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc s done.1).symm.trans
      x.entry.pc
    exact x.entry.retOut (done.2.symm.trans pc)
  · intro o h
    exact users path _ (labels ▸ List.mem_map_of_mem h)

/-- An entry state exists, and there the machine without kernel edges meets the
physical interface for every deployment and memory-model configuration. -/
theorem comparatorRecorded :
    ∃ r e k s, (XL r e k s ∧ OnCore s) ∧ InitialAccess r k s ∧
      ∀ (D : DeploymentConstraints r.os) (C : ChipMemConfig),
        let M := recordedSys r.main (fun _ _ _ _ => False)
        Physical r D M C s ∧ ∃ xs ks os t, PathOf M.step k s xs ks os k t ∧
          xs ≠ [] ∧ xs.length ≤ 35 ∧ CardReturned e.ret t ∧
          (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧
          resultFrame r k s (SignerFootprint r) 0
            (fun v => v = (e.a.lessThanBit e.b).toBitVec) k t := by
  obtain ⟨r,e,k,s,x,⟨i,chip⟩,access⟩ := entryAccessWitness
  refine ⟨r,e,k,s,⟨x,i,chip⟩,access,
    fun D C => ⟨recordedPhysical D C fun _ _ _ _ h => h.elim,?_⟩⟩
  obtain ⟨xs,ks,os,t,path,some_,len,_,_,rest⟩ :=
    comparatorReturns (fun _ _ _ _ => False) x (OnCore.facts ⟨i,chip⟩) access
  exact ⟨xs,ks,os,t,path,some_,len,rest⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
