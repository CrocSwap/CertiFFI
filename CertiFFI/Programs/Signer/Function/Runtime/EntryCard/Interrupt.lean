/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NoResidual
public import CertiFFI.Card.Interrupt.FetchOffGICDefs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs

/-! D2712. Logical observations on a raw source-labelled path. No deployment
law is asserted here. The caller supplies the per-step OS and ISA facts. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealStep (PathOf)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
set_option autoImplicit false

open IsaWitness.Std.Translate

def content (k : LinuxK) (s : State) (v : VA) := OSWitness.Linux.space.content k (userSide s) v

/-- Equality at clean boundaries, including the saved user view when parked. -/
structure Same (P : VA → Prop) (k : LinuxK) (s : State) (l : LinuxK) (t : State) : Prop where
  regs : userRegs s = userRegs t
  bytes : ∀ v, TagClosed P v → content k s v = content l t v

/-- Pending writes may overlay any subset of the next instruction's bytes.
Each retry sees the same inputs or must prove insensitivity to this overlay.
Only a retirement can advance the register state. -/
structure Near (P : VA → Prop) (k : LinuxK) (s : State) (todo : List RunStep)
    (l : LinuxK) (t : State) : Prop where
  regs : userRegs s = userRegs t
  bytes : ∀ v, TagClosed P v → content l t v = content k s v ∨
    ∃ p rest, todo = p :: rest ∧ content l t v = content k p.post v

def translated (s : State) (v : VA) (pa : Nat) : Prop :=
  el0ReadPA? s v = some pa ∨ IsaWitness.Std.Leak.el0WritePA? s v = some pa ∨
    el0FetchPA? s v = some pa

/-- Freeze translation at EL0 before the exception. Compare the physical
bytes there with the actual intermediate state, before kernel handling. -/
def entryDelta (s t : State) (v : VA) : Prop :=
  ∃ pa, translated s v pa ∧ s.mem.get? pa ≠ t.mem.get? pa

def delta (st : RunStep) (o : Source) (v : VA) : Prop :=
  v.getLsbD 55 = false ∧ match o with
    | .user => userMem st.pre v ≠ userMem st.post v
    | .entry t => entryDelta st.pre t v
    | _ => False

/-- Extend the entry interface with the actual source of each atomic
action. The OS part starts at the intermediate state of an exception. -/
def boundary (st : RunStep) (o : Source) : State :=
  match o with
  | .entry t => t
  | _ => st.pre

/-- Candidate restoration, not a signed deployment row. Config includes
hidden controls and successful-access consistency. No demand for residency
or return. Nonsyscall wake restores the saved continuation unchanged. -/
structure Restores (P : VA → Prop) (Config : LinuxK → State → Prop)
    (k : LinuxK) (st : RunStep) (o : Source) (l : LinuxK) : Prop where
  kept : Same P k (boundary st o) l st.post
  wake : ∀ a b, o = .wake a b → a = b ∧ a = userRegs st.pre
  config : Config l st.post

/-- Keep the raw OSW action and the law for its specific entry or wake. -/
def candidate (r : LaunchRecord) (D : DeploymentConstraints r.os)
    (P : VA → Prop) (Config : LinuxK → State → Prop) : Edge :=
  withAtomic r.main fun k st o l =>
    OSWitness.Standard.SealStep.AtomicAction r.vvar r.vdso r.fa Rat D r.tidOf r.main k l st ∧
    OSWitness.Standard.V1ProcessFrame.Local r.vvar r.vdso r.fa Rat D r.tidOf k l st o ∧
    Restores P Config k st o l

/-- Subsequence of committed instructions with both user register views. In particular, a previous
allocator return remains available to a caller with a history-based W. -/
inductive Includes : List RunStep → List RunStep → Prop
  | nil : Includes [] []
  | skip {xs ys} (st) : Includes xs ys → Includes xs (ys ++ [st])
  | add {xs ys} {p st : RunStep} : Includes xs ys →
      userRegs p.pre = userRegs st.pre → st.pre.regs.PSTATE.EL = 0#2 →
      userRegs p.post = userRegs st.post → Includes (xs ++ [p]) (ys ++ [st])

def StableWrites (W : List RunStep → VA → Prop) : Prop :=
  ∀ xs ys, Includes xs ys → ∀ v, TagClosed (W xs) v → TagClosed (W ys) v

/-- Compare actual user deltas with the reference user view. This is local
to one instruction and depends on neither its caller nor the allowed W. -/
def subchange (p st : RunStep) (o : Source) : Prop :=
  ∀ v, delta st o v → userMem p.pre v ≠ userMem p.post v

/-- ISA obligation restricted to instructions the card actually enters.
An ordinary step retires. An exception either retires exactly once before
handoff or retries with compatible effects. The OS handles the rest. -/
structure Supply (P : VA → Prop) (Config : LinuxK → State → Prop)
    (k : LinuxK) (p : RunStep) : Prop where
  cycle : Config k p.pre → ∀ l (st : RunStep), Config l st.pre → (st.pre = p.pre ∨ NoResidual.AtFetch st.pre) →
    Near P k p.pre [p] l st.pre → SailCycleV42 Rat st.pre st.post →
    st.pre.regs.PSTATE.EL = 0#2 → st.post.regs.PSTATE.EL = 0#2 →
    Same P k p.post l st.post ∧ subchange p st .user ∧ Config l st.post
  entry : Config k p.pre → ∀ l (st : RunStep) t, Config l st.pre → (st.pre = p.pre ∨ NoResidual.AtFetch st.pre) →
    Near P k p.pre [p] l st.pre → EntryStep Rat st.pre t →
    (Same P k p.post l t ∨ Near P k p.pre [p] l t) ∧ subchange p st (.entry t)
  /-- D2785: at an EL0 actual state synchronized with this reference step, the
  fetch at the PC is off the GIC window (input to the architecture's origins). -/
  fetch : Config k p.pre → ∀ l (st : RunStep), Config l st.pre → (st.pre = p.pre ∨ NoResidual.AtFetch st.pre) →
    Near P k p.pre [p] l st.pre → st.pre.regs.PSTATE.EL = 0#2 →
    CertiFFI.Card.Interrupt.FetchNoGIC.FetchOffGIC st.pre

/-- All prefixes of this same uninterrupted run are in the supplied ISA
fragment. No separate recording, path witness or postcondition. -/
def Supported (P : VA → Prop) (Config : LinuxK → State → Prop) (k : LinuxK)
    (xs : List RunStep) : Prop := ∀ p ∈ xs, Supply P Config k p

def reflects (ps : List RunStep) (st : RunStep) (o : Source) : Prop :=
  ∀ v, delta st o v → ∃ p rest, ps = p :: rest ∧ userMem p.pre v ≠ userMem p.post v

/-- Paired raw paths. Each committed user effect reaches the uninterrupted
register and logical memory view on the actual kernel index. No elision of
attempted writes on stuttering edges. -/
inductive Matches (P : VA → Prop) (k : LinuxK) :
    List RunStep → List RunStep → List LinuxK → List Source → Prop
  | nil (l) : Matches P k [] [] [l] []
  | pause {ps xs ks os l q st o} :
      o ≠ .user → reflects ps st o → Matches P k ps xs (q :: ks) os →
      Matches P k ps (st :: xs) (l :: q :: ks) (o :: os)
  | commit {ps xs ks os l q} {p st : RunStep} {o} :
      (o = .user ∨ ∃ t, o = .entry t) →
      st.pre.regs.PSTATE.EL = 0#2 → userRegs p.pre = userRegs st.pre →
      subchange p st o → Same P k p.post q st.post →
      Matches P k ps xs (q :: ks) os →
      Matches P k (p :: ps) (st :: xs) (l :: q :: ks) (o :: os)

def attempts (W : List RunStep → VA → Prop) (xs : List RunStep) (os : List Source) : Prop :=
  ∀ i st o, xs[i]? = some st → os[i]? = some o →
    ∀ v, delta st o v → TagClosed (W (xs.take i)) v

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
