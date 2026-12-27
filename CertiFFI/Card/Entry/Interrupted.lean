/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.OriginTop
public import CertiFFI.Card.Interrupt.ProfileEntry
public import CertiFFI.Card.Entry.RecordedScope
public import CertiFFI.Card.Interrupt.Entry.Visits
public import CertiFFI.Card.Interrupt.Entry.LiveForm
public import CertiFFI.Card.Interrupt.Entry.RecordedReplay
public import CertiFFI.Card.Interrupt.Entry.Pointer
public import CertiFFI.Card.Interrupt.Entry.HostCfg
public import CertiFFI.Card.Interrupt.Entry.OnCore
public import CertiFFI.Card.Interrupt.Entry.TrustVWindow

/-!
# A certified function gives the same result when the kernel interrupts it

A certificate describes one uninterrupted run. `interrupted` extends it to every real execution of
the same call that starts under `Entry` and meets `Physical` and `Fetches`: if that execution
returns, then at its first return the user registers and the declared memory are those of the
certified run, and no attempted instruction changed a byte outside the declared destination. It does
not say that an interrupted call returns.
-/
open IsaWitness.Release.Export.Assumptions (ChipPremises)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.ModelIface.Model
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Interrupt
open OSWitness.Deploy.Execution.Assumptions CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt.Replay KitMem
open CertiFFI.Card.Interrupt.Entry
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

/-- What the caller and the system provide when the function is entered, beyond the certificate's
own entry conditions. `P` is the declared memory: code, arrays, tables and stack. -/
structure Entry (P : VA → Prop) (k : LinuxK) (s : State) : Prop where
  /-- The processor is a core of the NVIDIA GB10. -/
  core : OnCore s
  chip : ChipPremises (seeReset s)
  /-- Debugging, profiling and the other settings Linux maintains for a user program. -/
  os : IsaWitness.Std.Release.OsMaintainedPremises (seeReset s)
  run : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset s)
  /-- Linux runs at EL2 and takes the interrupts. -/
  host : HostCfg (seeReset s)
  /-- Declared memory is ordinary RAM, and a writable byte of it has no second mapping. -/
  access : EntryY.AccessOK (TagClosed P) k s

/-- The real machine during the call. `y` is the condition on every interruption: the kernel gives
back the same registers, the same bytes and permissions of the declared memory, and the same
machine settings. A signal handler on this thread, a debugger that changes registers, or a system
call is not such an interruption. -/
structure Physical (r : Launch) (P : VA → Prop) (D : DeploymentConstraints r.os)
    (M : RealSys) (C : ChipMemConfig) (s : State) : Prop where
  shape : AdequateShape r.main M
  isa : AdequateIsa Rat M
  labels : ∀ k st c src l, M.step k st (some c, src) l → src = .user
  c2 : RealC2 M C
  /-- `singleThreaded` is a label of the trace of one instruction: its memory accesses are those of
  this thread. Nothing here checks it, and it does not say that the process has no other thread. In
  `Result`, `c2`, `y` and the chain of states in `RealPath` limit what others may change. In
  `Going` (InterruptedShared.lean) the chain also has the steps `Others`: there others may change
  every byte outside the declared memory, if the conditions on the machine still hold. -/
  single : ∀ k st c src l, M.step k st (some c, src) l → c.trace.singleThreaded
  y : ∀ k st src l, M.step k st (none, src) l →
    EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main
      (TagClosed P) (entryControls (MachineProfile s)) k st src l

/-- Every real execution from `s` that meets `Physical` and `Fetches` and returns to `ret` ends, at
its first return, with the user registers and declared memory of `t`, and no instruction changes a
byte outside `W` on the way. -/
def Result (r : Launch) (P : VA → Prop) (k : LinuxK) (ret : VA) (W : VA → Prop)
    (s t : State) : Prop :=
  ∀ (D : DeploymentConstraints r.os) (M : RealSys) (C : ChipMemConfig), Physical r P D M C s →
    ∀ xs ks ls l u, RealPath M k s xs ks ls l u → Fetches xs ls →
      CardReturned ret u → (∀ st ∈ xs, ¬ CardReturned ret st.pre) →
      Same P k t l u ∧ attempts (fun _ => W) xs (ls.map Prod.snd)

/-- An instruction may be interrupted and retried at every recorded visit. -/
def Retry (op : Listing.Op) (align : Nat) : Prop :=
  ∀ {E : Env} {P : VA → Prop} {p : _root_.OSWitness.Machine.RunStep}, Retired E P p op align → OrdinaryRow P p op.encode

variable {r : Launch} {P Q : VA → Prop} {plan : AccessPlan} {E : Env} {k : LinuxK}
  {s t : State} {n : Nat} {pc : VA} {D : DeploymentConstraints r.os} {M : RealSys}
  {C : ChipMemConfig}

theorem Physical.observations (h : Physical r P D M C s) :
    AdequateObs r.vvar r.vdso r.fa Rat D r.tidOf M := by
  intro k st o src l step
  cases o with
  | none =>
    have y := h.y _ _ _ _ step
    refine ⟨⟨fun e => (Bool.false_ne_true e).elim, fun e => ?_⟩, y.source⟩
    subst src
    exact False.elim y.interrupt
  | some c =>
    obtain ⟨_, kind, _, _, pre, post, eq⟩ := h.shape _ _ _ _ _ step
    rw [h.labels _ _ _ _ _ step]
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, kind, eq, pre, post⟩

theorem Physical.inputs (h : Physical r P D M C s) (facts : CoreFacts s.regs) :
    Inputs r D M C P (entryConfig r P (MachineProfile s)) := by
  apply inputsOfY h.shape h.isa (fun _ _ _ _ step => (h.y _ _ _ _ step).action)
    h.observations h.c2 h.single (fun _ p => p.replay.2.2.1) _ h.y
  intro c isa controls tables fetch
  obtain ⟨_, hw, _⟩ := isa
  obtain ⟨data, walk⟩ := machineTopOrigins hw (controls.2.origins facts controls.1) tables fetch
  exact ⟨data, walk⟩

theorem Entry.config (x : Entry P k s) (atPC : At E pc s) :
    entryConfig r P (MachineProfile s) k s := by
  have facts := x.core.facts
  obtain ⟨_, _, _, cursor⟩ := atPC
  obtain ⟨_, _, _, start⟩ := cursor.ready.start
  have os := x.os
  have controls := MachineProfile.ofEntry (s := s) x.chip
    ⟨os.software, os.debugOff, os.catchQuiet, os.cycleReady, os.syncCfg, os.memCfg, os.pmuUserOff,
      os.noStep, start.H.hdataBacked⟩ x.run x.host.1 x.host.2.1 x.host.2.2
    (facts.get (by simp [claimRows])) (facts.get (by simp [claimRows]))
    (facts.get (by simp [claimRows])) cursor.ready.next
  unfold entryConfig EntryY.Config
  rw [ite_eq_left cursor.ready.el]
  exact ⟨controls, x.access⟩

theorem endLevel {main : Nat} {l : LinuxK} {xs : List _root_.OSWitness.Machine.RunStep} {ks os}
    (path : PathOf (cycleEdge main) k s xs ks os l t) (start : s.regs.PSTATE.EL = 0#2) :
    t.regs.PSTATE.EL = 0#2 := by
  induction path with
  | nil => exact start
  | cons _ e _ ih => exact ih e.2.2.2.2.2.2.2

/-- The one theorem behind every interrupted result. All premises except `entry` and `retry` are
facts the certificate already has. -/
theorem interrupted (good : E.Safe) (clears : E.clears) (atPC : At E pc s)
    (code : ∀ p w, E.code p w → ∀ i < 4, P (p + BitVec.ofNat 64 i)) (data : ∀ v, Q v → P v)
    (retry : ∀ pc op d, plan pc = some (op, d) → Retry op d)
    (entry : Entry P k s) (log : Recorded plan E Q n s t) (ret : t.regs._PC = E.ret) :
    Result r P k E.ret E.writes s t := by
  intro D M C phy
  obtain ⟨xs, ks, os, path, len, each⟩ := (log.widen data).visits r.main k
  have inside : ∀ p ∈ xs, Within E p := fun p hp => (each p hp).1
  have level : s.regs.PSTATE.EL = 0#2 := by
    obtain ⟨_, _, _, cursor⟩ := atPC
    exact cursor.ready.el
  have last := endLevel path level
  have done : CardReturned E.ret t := ⟨last, ret⟩
  have first : ∀ p ∈ xs, ¬ CardReturned E.ret p.pre := fun p hp early => (inside p hp).1 early.2
  have writes : boundedWrites (fun _ => E.writes) xs := by
    intro left p right split v lo diff
    have mem : p ∈ xs := by rw [split]; simp
    exact Classical.byContradiction fun out => diff ((inside p mem).2.2.1 v lo out).symm
  have evidence : ∀ p ∈ xs, cycleEdge r.main k p .user k → ∃ op : Listing.Op,
      OpenEvidence P p op.encode ∧ FullResidue s P p op.encode := by
    intro p hp edge
    obtain ⟨_, _, op, d, row, seen⟩ := each p hp
    have low := good.low _ _ seen.code
    have ref : Reference P p op.encode :=
      Reference.ofReady seen.cursor.ready edge low (code _ _ seen.code)
    have clean : CleanSpan p p.pre.regs._PC 4 := fun i hi =>
      ((inside p hp).2.2.1 _ (ref.byteLow hi) (good.clear _ _ seen.code i hi)).symm
    obtain ⟨plain, nr, site⟩ := retry _ _ _ row seen
    refine ⟨op, .ofReady ref seen.cursor.ready clean seen.cursor.bt nr plain, .inl (.inl ?_)⟩
    rcases site with branch | other
    · exact branch.residue
    · exact SiteProof.residue other
  have config := entry.config (r := r) atPC
  cases path with
  | nil =>
    obtain ⟨here, w, seen, _⟩ := atPC
    exact (good.miss _ _ seen (here.symm.trans ret)).elim
  | @cons _ _ _ _ _ p _ ps _ _ start step rest =>
    subst start
    obtain ⟨rfl, _, _, _, rfl, _, _, _⟩ := id step
    obtain ⟨_, ev, row⟩ := evidence p (by simp) step
    have zero : p.post.regs.PSTATE.BTYPE = 0#2 := by
      obtain ⟨_, _, _, _, _, clear⟩ := inside p (by simp)
      exact clear clears
    have supply : Supported P (entryConfig r P (MachineProfile p.pre)) k ps := by
      intro q hq
      obtain ⟨_, ev, row⟩ := evidence q (List.mem_cons_of_mem p hq) (edgeOfMem rest q hq)
      have bt := clearBefore rest clears zero
        (fun a ha => inside a (List.mem_cons_of_mem p ha)) q hq
      exact supplyOfForm (liveForm (tid := r.tidOf r.main) ⟨ev, bt⟩ row entry.core.facts)
    intro ys qs ls l u real fetch finish before
    exact pointerTransfer (phy.inputs entry.core.facts) step rest done first
      (liveOpenForm ev row entry.core.facts)
      supply config writes real fetch finish before

/-- The declared memory contains the code. -/
def CodeIn (E : Env) (P : VA → Prop) : Prop := ∀ p w, E.code p w → ∀ i < 4, P (p + BitVec.ofNat 64 i)

/-- The declared memory contains every address that the certificate records. -/
def DataIn (Q P : VA → Prop) : Prop := ∀ v, Q v → P v

/-- The interrupted form of a certificate whose uninterrupted result is `Done`. There is one final
state of the certified run, with that result, and every real execution that meets `Physical` and
`Fetches` and returns ends in the same user registers and declared memory. `Run` is the relation
that the certificate itself uses. -/
def Outcome (r : Launch) (P : VA → Prop) (k : LinuxK) (E : Env) (s : State)
    (Done : State → Prop) : Prop :=
  ∃ n dst, Run E n s dst ∧ dst.regs._PC = E.ret ∧ Done dst ∧ Result r P k E.ret E.writes s dst

/-- The same environment with the promise that every step ends with `BTYPE = 0`. Only the steps of
a run read this field, so the entry conditions for `E` also hold for `cleared E`. -/
abbrev cleared (E : Env) : Env := { E with clears := True }

/-- `cleared E` only adds a promise about every step, so a run there is a run of `E`. -/
theorem runOfCleared (run : Run (cleared E) n s t) : Run E n s t :=
  { run with
    path := fun main k => by
      obtain ⟨xs, ks, os, path, len, each⟩ := run.path main k
      refine ⟨xs, ks, os, path, len, fun p hp => ?_⟩
      obtain ⟨before, region, own, w, cursor, clear⟩ := each p hp
      exact ⟨before, region, own, w, cursor, fun _ => clear trivial⟩ }

/-- From a certificate to its interrupted form. The certificate is used at `cleared E`, so the
result needs no condition on `E.clears`. -/
theorem lift {Done : State → Prop} (good : E.Safe) (atPC : At E pc s)
    (code : ∀ p w, E.code p w → ∀ i < 4, P (p + BitVec.ofNat 64 i)) (data : ∀ v, Q v → P v)
    (retry : ∀ pc op d, plan pc = some (op, d) → Retry op d) (entry : Entry P k s)
    (spec : ∃ dst, Run (cleared E) n s dst ∧ Recorded plan (cleared E) Q n s dst ∧
      dst.regs._PC = E.ret ∧ Done dst) :
    Outcome r P k E s Done := by
  obtain ⟨dst, run, log, ret, done⟩ := spec
  exact ⟨n, dst, runOfCleared run, ret, done, interrupted (E := cleared E) ⟨good.region, good.miss, good.low, good.clear⟩
    trivial atPC code data retry entry log ret⟩

end CertiFFI.Card.Entry.Interrupted
end
