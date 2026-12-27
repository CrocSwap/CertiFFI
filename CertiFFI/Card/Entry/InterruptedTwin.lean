/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.InterruptedClaim

/-! The real execution may start in another state than the certified run, its twin. Both starts have the same user
registers, and every declared byte has the same content. In the real start a declared page may be absent: then its content
is what Linux keeps for it. The certificate needs every declared page present, so it speaks about the twin.
Here the twin is given. This file does not show that a real start has one. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy OSWitness.Standard
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Interrupt
open OSWitness.Deploy.Execution.Assumptions CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt.Replay KitMem
open CertiFFI.Card.Interrupt.Entry
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

/-- `twin` is a start of the certified run that fits the real start `s`. -/
structure Twin (r : Launch) (P : VA → Prop) (k : LinuxK) (twin s : State) : Prop where
  regs : userRegs twin = userRegs s
  bytes : ∀ v, TagClosed P v → Interrupt.content k s v = Interrupt.content k twin v
  /-- The conditions on the machine hold in both states. Each is compared with the settings of the real start. -/
  real : entryConfig r P (MachineProfile s) k s
  certified : entryConfig r P (MachineProfile s) k twin

variable {r : Launch} {P Q : VA → Prop} {plan : AccessPlan} {E : Env} {k : LinuxK} {s t twin : State} {n : Nat} {pc : VA}

/-- The start of the certified run may be the real one, if every declared page is present there. -/
theorem Entry.ownTwin (x : Entry P k s) (atPC : At E pc s) : Twin r P k s s :=
  ⟨rfl, fun _ _ => rfl, x.config atPC, x.config atPC⟩

/-- `Going` for a real execution that starts in `s`, compared with the certified run from `twin` to `t`. -/
def GoingFrom (r : Launch) (P : VA → Prop) (k : LinuxK) (ret : VA) (W : VA → Prop) (n : Nat) (twin s t : State) : Prop :=
  ∀ (D : DeploymentConstraints r.os) (M : RealSys) (C : ChipMemConfig), Physical r P D M C s →
    ∀ xs ks ls l u, RealPath (WithOthers M P (entryConfig r P (MachineProfile s))) k s xs ks ls l u → Fetches xs ls →
      (∀ st ∈ xs, ¬ CardReturned ret st.pre) →
      completed (ls.map Prod.snd) ≤ n ∧ attempts (fun _ => W) xs (ls.map Prod.snd) ∧
        (∃ ps, ps.length = n ∧ StandsAt r.main P k twin t ps xs ks (ls.map Prod.snd) l u) ∧ (CardReturned ret u → Same P k t l u)

/-- With the real start as its own twin this is `Going`. -/
theorem goingFrom_self {ret : VA} {W : VA → Prop} : GoingFrom r P k ret W n s s t ↔ Going r P k ret W n s t := Iff.rfl

/-- `going` for a real start that has a twin. -/
theorem goingTwin (good : E.Safe) (clears : E.clears) (atPC : At E pc twin)
    (code : ∀ p w, E.code p w → ∀ i < 4, P (p + BitVec.ofNat 64 i)) (data : ∀ v, Q v → P v)
    (retry : ∀ pc op d, plan pc = some (op, d) → Retry op d)
    (core : CoreFacts s.regs) (start : Twin r P k twin s) (log : Recorded plan E Q n twin t) (ret : t.regs._PC = E.ret) :
    GoingFrom r P k E.ret E.writes n twin s t := by
  intro D M C phy
  obtain ⟨xs, ks, os, path, len, each⟩ := (log.widen data).visits r.main k
  have inside : ∀ p ∈ xs, Within E p := fun p hp => (each p hp).1
  have level : twin.regs.PSTATE.EL = 0#2 := by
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
  cases path with
  | nil =>
    obtain ⟨here, w, seen, _⟩ := atPC
    exact (good.miss _ _ seen (here.symm.trans ret)).elim
  | @cons _ _ _ _ _ p _ ps _ _ begin step rest =>
    subst begin
    obtain ⟨rfl, _, _, _, rfl, _, _, _⟩ := id step
    obtain ⟨_, ev, row⟩ := evidence p (by simp) step
    have zero : p.post.regs.PSTATE.BTYPE = 0#2 := by
      obtain ⟨_, _, _, _, _, clear⟩ := inside p (by simp)
      exact clear clears
    have supply : Supported P (entryConfig r P (MachineProfile s)) k ps := by
      intro q hq
      obtain ⟨_, ev, row⟩ := evidence q (List.mem_cons_of_mem p hq) (edgeOfMem rest q hq)
      have bt := clearBefore rest clears zero
        (fun a ha => inside a (List.mem_cons_of_mem p ha)) q hq
      exact supplyOfForm (liveForm (tid := r.tidOf r.main) ⟨ev, bt⟩ row core)
    intro ys qs ls l u real fetch before
    have inputs := phy.inputs (D := D) (M := M) (C := C) core
    have form : OpenForm P (entryConfig r P (MachineProfile s)) k p := liveOpenForm (tid := r.tidOf r.main) ev row core
    have same : OpenStart P k p k p.pre := ⟨.of_eq rfl, fun _ _ => .inl rfl⟩
    obtain ⟨_, _, _, _, _, cycle, low, out⟩ := id step
    have own := (form start.certified k p.pre start.certified (.inl rfl) same low).2 p.post cycle
    unfold OpenOutcome at own
    rw [ite_eq_left out] at own
    obtain ⟨count, wrote, place, back⟩ :=
      prefixOpen (inputs.projectShared real fetch) before step rest done first form supply start.certified own.2 start.real writes
        ⟨.of_eq start.regs, fun v hv => .inl (start.bytes v hv)⟩
    exact ⟨len ▸ count, wrote, ⟨_, len, place⟩, back⟩

/-- `Covered` for a real start `s` and a certified run from `twin`. -/
def CoveredFrom (r : Launch) (P : VA → Prop) (k : LinuxK) (E : Env) (twin s : State) (Fits : Nat → Prop)
    (Done : State → Prop) : Prop :=
  ∃ n dst, Run E n twin dst ∧ dst.regs._PC = E.ret ∧ Fits n ∧ Done dst ∧ GoingFrom r P k E.ret E.writes n twin s dst

/-- `cover` for a real start that has a twin. The certificate is used only at the twin. -/
theorem coverTwin {Fits : Nat → Prop} {Done : State → Prop} (good : E.Safe) (atPC : At E pc twin)
    (code : ∀ p w, E.code p w → ∀ i < 4, P (p + BitVec.ofNat 64 i)) (data : ∀ v, Q v → P v)
    (retry : ∀ pc op d, plan pc = some (op, d) → Retry op d) (core : CoreFacts s.regs) (start : Twin r P k twin s) (fits : Fits n)
    (spec : ∃ dst, Run (cleared E) n twin dst ∧ Recorded plan (cleared E) Q n twin dst ∧ dst.regs._PC = E.ret ∧ Done dst) :
    CoveredFrom r P k E twin s Fits Done := by
  obtain ⟨dst, run, log, ret, done⟩ := spec
  exact ⟨n, dst, runOfCleared run, ret, fits, done, goingTwin (E := cleared E)
    ⟨good.region, good.miss, good.low, good.clear⟩ trivial atPC code data retry core start log ret⟩

/-- `cover` is the special case in which the real start is its own twin. -/
theorem coverSelf {Fits : Nat → Prop} {Done : State → Prop} (good : E.Safe) (atPC : At E pc s)
    (code : ∀ p w, E.code p w → ∀ i < 4, P (p + BitVec.ofNat 64 i)) (data : ∀ v, Q v → P v)
    (retry : ∀ pc op d, plan pc = some (op, d) → Retry op d) (entry : Entry P k s) (fits : Fits n)
    (spec : ∃ dst, Run (cleared E) n s dst ∧ Recorded plan (cleared E) Q n s dst ∧ dst.regs._PC = E.ret ∧ Done dst) :
    Covered r P k E s Fits Done :=
  coverTwin good atPC code data retry entry.core.facts (entry.ownTwin atPC) fits spec

end CertiFFI.Card.Entry.Interrupted

namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.RetryPlan
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Linux OSWitness.Deploy IsaWitness.Std
set_option autoImplicit false
variable {E : Env} {twin : State} {scope : BitVec 64 → Prop} {Done : State → Prop} {pc : BitVec 64}

/-- `Interruptible` for real calls that start in another state than the certified run. The claim holds at `twin`. The real
start `s` may be any state on a GB10 core that has `twin` as its twin. -/
def InterruptibleFrom (E : Env) (twin : State) (scope : BitVec 64 → Prop) (fits : Nat → Prop) (Done : State → Prop) : Prop :=
  E.ret.toNat < 2^55 → twin.regs.gpr[30] = E.ret →
    ∀ (launch : Launch) (declared : BitVec 64 → Prop) (kernel : LinuxK) (s : State),
      Interrupted.CodeIn E declared → Interrupted.DataIn scope declared → OnCore s →
      Interrupted.Twin launch declared kernel twin s →
      Interrupted.CoveredFrom launch declared kernel E twin s fits Done

theorem Returns.interruptibleFrom {fs : List Code} {steps : Nat} {fits : Nat → Prop}
    (h : Returns (planOf fs) (Interrupted.cleared E) twin scope steps Done) (le : fits steps) (ok : retryable fs = true)
    (good : E.Safe) (start : At E pc twin) : InterruptibleFrom E twin scope fits Done :=
  fun low lr _ _ _ _ code data core same =>
    Interrupted.coverTwin good start code data (retries ok) core.facts same le (h low lr)

theorem Stops.interruptibleFrom {fs : List Code}
    (h : Stops (planOf fs) (Interrupted.cleared E) twin scope Done) (ok : retryable fs = true)
    (good : E.Safe) (start : At E pc twin) : InterruptibleFrom E twin scope (fun _ => True) Done :=
  fun low lr _ _ _ _ code data core same =>
    (h low lr).elim fun _ h => Interrupted.coverTwin good start code data (retries ok) core.facts same trivial h

/-- The claim of today follows: the real start is its own twin. -/
theorem InterruptibleFrom.own {fits : Nat → Prop} (h : InterruptibleFrom E twin scope fits Done) (start : At E pc twin) :
    Interruptible E twin scope fits Done :=
  fun low lr launch declared kernel code data entry =>
    h low lr launch declared kernel twin code data entry.core (entry.ownTwin start)

end CertiFFI.Card.Entry.CallSafety.Claim
end
