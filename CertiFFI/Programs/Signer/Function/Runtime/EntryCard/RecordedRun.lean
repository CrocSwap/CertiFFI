/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Joint
public import CertiFFI.Card.Replayed.Cycle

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
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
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

variable {r : LaunchRecord} {s : State} {k l : LinuxK} {st : RunStep} {atomic : Edge}

/-- Any completed user step from a configured state is an edge of the machine. -/
theorem recordedStep (core : OnCore s) (step : user r.main k st .user l)
    (cfg : entryConfig r (SignerFootprint r) (MachineProfile s) k st.pre)
    (fetch : FetchNoGIC.FetchOffGIC st.pre) :
    ∃ c, (recordedSys r.main atomic).step k st (some c, .user) l := by
  have whole := step
  obtain ⟨_,_,_,_,_,cy,el,_⟩ := step
  obtain ⟨_,chip⟩ := core
  unfold entryConfig EntryY.Config at cfg
  rw [ite_eq_left el] at cfg
  obtain ⟨⟨base,profile⟩,access⟩ := cfg
  have disj : WalkDisj.ReadDescDisj st.pre := by
    intro x y d pa tr read
    have lo := profile.replay.2.2.1.low (v := x) (p := pa) (.inl read)
    exact access.tables x pa lo (.inl read) y d tr ⟨false,true,false,true⟩
  obtain ⟨c,start,post,mem,rec⟩ :=
    CertiFFI.Card.Replayed.cycle cy base (profile.origins chip base) disj fetch True
  exact ⟨c,.inl ⟨c,rfl,whole,start,post,mem,rec⟩⟩

/-- The machine meets the physical interface once its kernel edges do. -/
theorem recordedPhysical (D : DeploymentConstraints r.os) (C : ChipMemConfig)
    (y : ∀ k st src l, atomic k st src l →
      EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main
        (TagClosed (SignerFootprint r)) (entryControls (MachineProfile s)) k st src l) :
    Physical r D (recordedSys r.main atomic) C s where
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

/-- An uninterrupted run in the supported fragment is a path of the machine. -/
theorem recordedPath {t : State} {xs : List RunStep} {ks : List LinuxK} {os : List Source}
    {k l : LinuxK} {u : State} (core : OnCore s)
    (path : PathOf (user r.main) k u xs ks os l t)
    (init : entryConfig r (SignerFootprint r) (MachineProfile s) k u)
    (all : Supported (SignerFootprint r)
      (entryConfig r (SignerFootprint r) (MachineProfile s)) k xs) :
    ∃ ls, PathOf (recordedSys r.main atomic).step k u xs ks ls l t ∧ ls.map (·.2) = os := by
  induction path with
  | nil => exact ⟨[],.nil _ _,rfl⟩
  | @cons k k' _ _ _ st o rest ks _ eq step _ ih =>
    have base : entryConfig r (SignerFootprint r) (MachineProfile s) k st.pre := eq.symm ▸ init
    have whole := step
    obtain ⟨rfl,_,_,_,rfl,cy,el,last⟩ := step
    have same : Same (SignerFootprint r) k st.pre k st.pre := ⟨rfl,fun _ _ => rfl⟩
    have supply := all st (.head _)
    have fetch := supply.fetch base k st base (.inl rfl) same.near el
    have next := (supply.cycle base k st base (.inl rfl) same.near cy el last).2.2
    obtain ⟨c,edge⟩ := recordedStep (atomic := atomic) core whole base fetch
    obtain ⟨ls,tail,labels⟩ := ih next (fun p h => all p (.tail _ h))
    exact ⟨_,.cons eq edge tail,by simp [labels]⟩

/-- From every entry state, on every core, the comparator returns on the
machine. The kernel edges are arbitrary and the machine does not mention the
entry state, so this run can follow interruptions at the entry. -/
theorem comparatorReturns {e : LArgs} (atomic : Edge) (x : XL r e k s) (core : OnCore s)
    (access : InitialAccess r k s) :
    ∃ xs ks os t, PathOf (recordedSys r.main atomic).step k s xs ks os k t ∧
      xs ≠ [] ∧ xs.length ≤ 35 ∧ (∀ o ∈ os, o.2 = .user) ∧ CardReturned e.ret t ∧
      (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧
      resultFrame r k s (SignerFootprint r) 0
        (fun v => v = (e.a.lessThanBit e.b).toBitVec) k t := by
  obtain ⟨xs,ks,os,t,path,len,done,first,out,_⟩ := lessThanBit r e k s x
  obtain ⟨_,chip⟩ := core
  have initial := x.initial chip access
  have all := (coverage_iff_supported path done first).mp initial.2
  obtain ⟨ls,real,labels⟩ := recordedPath (atomic := atomic) ⟨_,chip⟩ path initial.1 all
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
  refine ⟨xs,ks,ls,t,real,?_,len,?_,done,first,out⟩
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
  obtain ⟨xs,ks,os,t,path,some_,len,_,rest⟩ :=
    comparatorReturns (fun _ _ _ _ => False) x ⟨i,chip⟩ access
  exact ⟨xs,ks,os,t,path,some_,len,rest⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
