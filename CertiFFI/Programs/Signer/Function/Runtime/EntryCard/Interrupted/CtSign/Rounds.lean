/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.After
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Back
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.System

/-! The signer interrupted at its entry: the rounds, and the signer's run to its return. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.WholeRun
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.FirstReturn CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.CTKernel
open Gen.CtEcdsaSignEnvelope Gen.CtEcdsaSignEnvelopeBlocks ECDSA
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Machine OSWitness.Linux OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Standard.V1ProcessFrame (Source)
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
set_option autoImplicit false

variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
  {a : CtSignArgs} {r : LaunchRecord} {k : LinuxK} {s : State} {F : ArmFull.Feature → Bool}
  {sk msg : Bytes 32} {nd : Option (Bytes 32)}

theorem atEntry (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (facts : CoreFacts s.regs) :
    At (imageEnv witnessLayout a witnessImage) (pcAt (envBase witnessLayout) 0) s := by
  have pc : witnessLayout.textBase + BitVec.ofNat 64 witnessLayout.envOff =
      pcAt (envBase witnessLayout) 0 := by simp [pcAt,envPlace]
  have h := x.atEntry facts (witnessPlacement.text (a := a)) x.system.btype x.system.os.dataBacked
  rw [pc] at h
  exact h

/-- The signer's whole run and its replay certificates, from one entry. -/
theorem run (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (ctx : Bytes 200)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s) (core : OnCore s)
    (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s) :
    (∃ n t, Run (imageEnv witnessLayout a witnessImage) n s t ∧ t.regs._PC = a.ret) ∧
      ReturnForms r witnessLayout a (imageEnv witnessLayout a witnessImage) k s := by
  let u := EnvelopeRows.context a s
  have slots : ∀ j < Gen.CtEcdsaSignEnvelope.count,
      EnvelopePlan.access u (pcAt (envBase witnessLayout) j) = some (operands j,8) := by
    intro j hj
    change j < listing.count at hj
    have h := (EnvelopePlan.atWord (c := u) (u := u) (l := listing) rfl rfl
      List.mem_cons_self j hj a).2
    rw [CT0Route.Context.pc, ite_eq_right (Nat.ne_of_lt hj),
      show u.base listing = envBase witnessLayout from EnvelopeRows.sharedBase, EnvelopePlan.width] at h
    exact h
  obtain ⟨place,bl⟩ := EnvelopeRows.placementOfSlots slots
  have child := (EnvelopeRows.recordedChild hf hs ctx x core acc).withEnvelope (EnvelopePlan.placed rfl)
  obtain ⟨⟨n,t,walk,returned,_⟩,forms⟩ := EnvelopeRows.run
    (c := entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd) (r := r) (k := k)
    (scalar := Linked.scalarBase) (tab := Linked.table Linked.shaBase)
    witnessPlacement (Linked.entryProgram _ ctx x core acc) (x.start core.facts acc rfl) place bl
    (fun p op d => EnvelopePlan.dispatch u p op d) child
    core.facts x.system.disjoint x.user.link (atEntry x core.facts) (entrySnap_at s) x.system.btype
  exact ⟨⟨n,t,walk,returned⟩,forms⟩

private theorem users {n : Nat} {k l : LinuxK} {u t : State} {xs : List RunStep}
    {ks : List LinuxK} {os : List Source} (p : PathOf (user n) k u xs ks os l t) :
    ∀ o ∈ os, o = .user := by
  induction p with
  | nil => simp
  | cons _ step _ ih =>
    intro o h
    rcases List.mem_cons.mp h with rfl | h
    · exact step.1
    · exact ih o h

private theorem edges {n : Nat} {k l : LinuxK} {u t : State} {xs : List RunStep}
    {ks : List LinuxK} {os : List Source} (p : PathOf (cycleEdge n) k u xs ks os l t) :
    ∀ p ∈ xs, cycleEdge n k p .user k := by
  induction p with
  | nil => simp
  | cons _ step _ ih =>
    obtain ⟨rfl,b,c,d,rfl,e⟩ := show cycleEdge _ _ _ _ _ from step
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl,b,c,d,rfl,e⟩
    · exact ih p h

/-- The signer's entry is not its return address: its first step lies inside its region. -/
theorem away (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (facts : CoreFacts s.regs)
    (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s) : s.regs._PC ≠ a.ret := by
  obtain ⟨u,_,two,_⟩ := SystemFetch.system witnessPlacement x facts acc
  obtain ⟨xs,ks,os,path,len,each⟩ := two.path r.main k
  cases path with
  | nil => cases len
  | cons eq _ _ => exact eq ▸ (each _ (.head _)).1

/-- The signer's run to its return is a path of the recorded machine, for any kernel edges. Every
fetch on it has no open choice. -/
theorem returns (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (atomic : Edge)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s) (core : OnCore s)
    (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s) :
    ∃ xs ks os t, PathOf (recordedSys r.main atomic).step k s xs ks os k t ∧
      xs ≠ [] ∧ (∀ o ∈ os, o.2 = .user) ∧ (∀ st ∈ xs, NoResidual.AtFetch st.pre) ∧
      CardReturned a.ret t ∧ (∀ st ∈ xs, ¬ CardReturned a.ret st.pre) := by
  obtain ⟨⟨n,t,walk,returned⟩,forms⟩ := run hf hs Shared.ctx x core acc
  obtain ⟨xs,ks,os,path,len,each⟩ := walk.path r.main k
  have visits := forms n t walk returned xs ks os path len each
  have init := x.initial core.facts acc (atEntry x core.facts)
  have all : Supported (ctFullScope witnessLayout a)
      (entryConfig r (ctFullScope witnessLayout a) (MachineProfile s)) k xs :=
    fun p hp => supplyOfForm (visits p hp (edges path p hp))
  obtain ⟨ls,real,labels⟩ := recordedPath (atomic := atomic) core.facts path init all
  have stop : ∀ st ∈ xs, ¬ CardReturned a.ret st.pre := fun st h early => (each st h).1 early.2
  have el : t.regs.PSTATE.EL = 0#2 := by
    have aux : ∀ {k l : LinuxK} {u t : State} {xs : List RunStep} {ks : List LinuxK} {os : List Source},
        PathOf (user r.main) k u xs ks os l t → u.regs.PSTATE.EL = 0#2 → t.regs.PSTATE.EL = 0#2 := by
      intro k l u t xs ks os p
      induction p with
      | nil => exact id
      | cons _ e _ ih => exact fun _ => ih e.2.2.2.2.2.2.2
    exact aux path x.env.level
  refine ⟨xs,ks,ls,t,real,?_,?_,fun p hp => Replay.clean (each p hp),⟨el,returned⟩,stop⟩
  · rintro rfl
    cases path
    exact away x core.facts acc returned
  · intro o h
    exact users path _ (labels ▸ List.mem_map_of_mem h)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.WholeRun

namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open IsaWitness.Std (State)
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false

variable {a : CtSignArgs} {F : ArmFull.Feature → Bool} {sk msg : Bytes 32}
  {nd : Option (Bytes 32)} {entry s t : State}

/-- What the signer needs at its entry. -/
def Ready (a : CtSignArgs) (F : ArmFull.Feature → Bool) (sk msg : Bytes 32) (nd : Option (Bytes 32))
    (s : State) : Prop :=
  CtSignX witnessLayout a witnessImage F sk msg nd record kernel s ∧ OnCore s ∧
    EntryY.AccessOK (ctFullScope witnessLayout a) kernel s

/-- What an interrupt needs of the state it arrives in, beside readiness. -/
structure Open (s : State) : Prop where
  unmasked : s.regs.PSTATE.I = 0#1
  map : userMap s = userMap state
  zero : ∀ i < 8, userMem s (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = some 0

/-- What the return from the kernel has to leave: `t` for the interrupted `s`. -/
structure Back (a : CtSignArgs) (F : ArmFull.Feature → Bool) (sk msg : Bytes 32)
    (nd : Option (Bytes 32)) (entry s t : State) : Prop where
  resume : ∃ v, Resume Rat v t
  view : userSide t = userSide s
  keys : pacKeysOf t = pacKeysOf state
  unmasked : t.regs.PSTATE.I = 0#1
  profile : MachineProfile entry t
  ready : Ready a F sk msg nd t

theorem Open.back (h : Open s) (b : Back a F sk msg nd entry s t) : Open t where
  unmasked := b.unmasked
  map := (congrArg UserSide.map b.view).trans h.map
  zero i hi := (congrFun (congrArg UserSide.mem b.view) _).trans (h.zero i hi)

/-- A return to `t` is also a return for an interrupt that arrives in `t`. -/
theorem Back.same (b : Back a F sk msg nd entry s t) : Back a F sk msg nd entry t t :=
  { b with view := rfl }

theorem config (p : MachineProfile entry s) (r : Ready a F sk msg nd s) :
    entryConfig record (ctFullScope witnessLayout a) (MachineProfile entry) kernel s := by
  have h := r.1.initial r.2.1.facts r.2.2 (WholeRun.atEntry r.1 r.2.1.facts)
  unfold entryConfig EntryY.Config at h ⊢
  rw [ite_eq_left r.1.env.level] at h ⊢
  exact ⟨⟨h.1.1,p⟩,h.2⟩

/-- The signer's first fetch has no open translation choice. -/
theorem firstFetch (r : Ready a F sk msg nd s) : NoResidual.AtFetch s := by
  obtain ⟨eq,_,_,cur⟩ := WholeRun.atEntry r.1 r.2.1.facts
  rw [← eq] at cur
  exact SystemFetch.atFetch cur

/-- One interruption at the signer's entry. -/
theorem one (D : DeploymentConstraints record.os) (o : Open s) (p : MachineProfile entry s)
    (r : Ready a F sk msg nd s) (b : Back a F sk msg nd entry s t) :
    ∃ x, Round record D (ctFullScope witnessLayout a) (entryControls (MachineProfile entry))
      (Ready a F sk msg nd) kernel s t (arrival s) (handled s t) x := by
  have pc := r.1.user.pc
  refine filled D (config p r) r.1.env.level r.1.system.btype o.unmasked ?_ ?_ (firstFetch r) o.map o.zero
    b.view b.keys (config b.profile b.ready) b.ready.1.env.level b.resume b.ready
  · rw [pc]
    have al : (witnessLayout.textBase + BitVec.ofNat 64 witnessLayout.envOff).toNat % 4 = 0 := by
      decide +kernel
    exact al
  · intro i hi
    rw [pc]
    have off : witnessLayout.envOff = 0 := by decide +kernel
    have len : 4 ≤ witnessLayout.textLen := by decide +kernel
    refine ⟨_,.inl ⟨i,by omega,?_⟩,rfl⟩
    rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-! The concrete start. -/
variable (i : Fin 2)

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts in
theorem sameMap : userMap cs = userMap state := by
  have hm : cs.mem = state.mem := by
    have h : ∀ bt m, (initial bt m).mem = m := fun _ _ => rfl
    have b : byteOf .ctKernel = byteOf .seal := by funext j; unfold byteOf; rfl
    unfold cs state stateOf
    rw [h, h]
    unfold memoryOf; rw [b]
  have e : ∀ m, (initial .ctKernel m).regs =
      Callees.editRegs (initial .seal m).regs ctKernelEntry (Vector.ofFn initialX) := fun _ => rfl
  have q : cs.regs = Callees.editRegs state.regs ctKernelEntry (Vector.ofFn initialX) := by
    have h : ∀ bt m, (initial bt m).regs = (initial bt ∅).regs := fun _ _ => rfl
    unfold cs state stateOf
    rw [h, h .seal]
    exact e ∅
  have hc : ∀ v, IsaWitness.Std.Translate.cfgAt cs v = IsaWitness.Std.Translate.cfgAt state v := by
    intro v
    apply IsaWitness.Release.Export.S3RebuildCfg.cfgAt_of_agree
    rw [q]
    exact Callees.agree_edit (ls := IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs) state.regs
      ctKernelEntry (Vector.ofFn initialX) (by decide +kernel) (by decide +kernel)
  have mm : IsaWitness.Std.Translate.memOf cs = IsaWitness.Std.Translate.memOf state := by
    unfold IsaWitness.Std.Translate.memOf; rw [hm]
  funext va
  simp only [userMap, readTranslation, fetchTranslation, IsaWitness.Std.UserTranslation.readTranslation,
    IsaWitness.Std.UserTranslation.fetchTranslation, IsaWitness.Std.Translate.el0ReadPA?,
    IsaWitness.Std.Translate.el0Write?, IsaWitness.Std.Translate.el0FetchPA?, hc, mm]

theorem opened : Open (start i) := by
  refine ⟨?_, (funext (same i).map).trans ((funext (Shared.userMap_eq i)).trans sameMap), critical i⟩
  rw [regs0]; decide +kernel

theorem keys0 : pacKeysOf (start i) = pacKeysOf state := by
  have b : ∀ m, pacKeysOf (initial .seal m) = pacKeysOf (initial .seal ∅) := fun _ => rfl
  have c : pacKeysOf (start i) = pacKeysOf (initial .seal ∅) := by
    unfold pacKeysOf; rw [regs0]; rfl
  exact c.trans (b (memoryOf .seal)).symm

/-- The start and the state after one real return, with all that the rounds need. -/
theorem landing : ∃ t, t ≠ start i ∧ Ready Shared.args Shared.F (Shared.key i) Shared.msg none (start i) ∧
    MachineProfile (start i) (start i) ∧
    Back Shared.args Shared.F (Shared.key i) Shared.msg none (start i) (start i) t := by
  obtain ⟨t, res, regs, mem⟩ := returns i
  obtain ⟨r, see, w⟩ := kept0 i regs mem
  obtain ⟨a, b, c⟩ := ready r w see (profile i).2 (x i) (on i) (access i)
  refine ⟨t, moved i regs, ⟨x i, on i, access i⟩, (profile i).2, res, r.side, ?_, ?_,
    r.profile (profile i).2, a, b, c⟩
  · refine Eq.trans ?_ (keys0 i)
    unfold pacKeysOf
    simp only [see.wide _ (show Bank_BitVec_64.APIAKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show Bank_BitVec_64.APIAKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show Bank_BitVec_64.APIBKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show Bank_BitVec_64.APIBKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show Bank_BitVec_64.APDAKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show Bank_BitVec_64.APDAKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show Bank_BitVec_64.APDBKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show Bank_BitVec_64.APDBKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show Bank_BitVec_64.APGAKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show Bank_BitVec_64.APGAKeyLo_EL1 ≠ _ by decide) (by decide)]
  · rw [see.ps]; exact (opened i).unmasked

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign
end
