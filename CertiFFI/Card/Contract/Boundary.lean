/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SealStep
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat

/-! Model call boundaries. A trace keeps each instruction's observation and
each syscall's intermediate exception state. A terminal event has no resume
state, so it is recorded separately from the prefix of continuing steps. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Contract.Boundary
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
set_option autoImplicit false

structure Trace where
  steps : List RunStep
  kernels : List LinuxK
  labels : List (Source × Option CycleObs)

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)

/-- The uninterrupted model permits user cycles and returning synchronous
syscalls of the calling thread. Local ties the syscall footprint to that
same exception state. No interrupt, park, peer or environment step. -/
def edge (k : LinuxK) (st : RunStep) (label : Source × Option CycleObs) (l : LinuxK) : Prop :=
  (∃ c, label = (.user, some c) ∧ UserCycle Rat main st c ∧ l = k) ∨
  (∃ t, label = (.entry t, none) ∧ st.n = main ∧
    Local vvar vdso fa Rat D tidOf k l st (.entry t) ∧ SvcEntry st.pre t ∧
    (linuxOS vvar vdso fa).Event st.pre t k (tidOf main) (.resume st.post (tidOf main) l) ∧
    ∀ r w y sp, st.kind = .atomic r w y sp → sp = none)

/-- The caller, callee and frame conditions all refer to one trace. -/
def Path (k : LinuxK) (s : State) (tr : Trace) (l : LinuxK) (t : State) : Prop :=
  PathOf (edge D tidOf main) k s tr.steps tr.kernels tr.labels l t

def AtReturn (ret : VA) (t : State) : Prop :=
  t.regs.PSTATE.EL = 0#2 ∧ t.regs._PC = ret

def FirstReturn (k : LinuxK) (s : State) (tr : Trace) (l : LinuxK) (t : State) : Prop :=
  Path D tidOf main k s tr l t ∧ AtReturn s.regs.gpr[30] t ∧
    ∀ st ∈ tr.steps, ¬ AtReturn s.regs.gpr[30] st.pre

/-- A call which terminates the process. The last kernel record is the one
just before the terminal event. No caller return is crossed on the way. -/
def Exits (k : LinuxK) (s : State) (tr : Trace) (l : LinuxK)
    (p t : State) (code : UInt8) : Prop :=
  Path D tidOf main k s tr l p ∧
    (∀ st ∈ tr.steps, ¬ AtReturn s.regs.gpr[30] st.pre) ∧
    ¬ AtReturn s.regs.gpr[30] p ∧ EntryStep Rat p t ∧ SvcEntry p t ∧
    (linuxOS vvar vdso fa).Event p t l (tidOf main) (.terminal (.exited code))

/-- The ordered observations can be paired with the steps without truncation.
This does not assume equality of observations between two runs. -/
theorem Path.lengths {k s tr l t} (h : Path D tidOf main k s tr l t) :
    tr.labels.length = tr.steps.length ∧ tr.kernels.length = tr.steps.length + 1 := by
  cases tr
  unfold Path at h
  simp only at h ⊢
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => simp only [List.length_cons, ih.1, ih.2, and_self]

end CertiFFI.Card.Contract.Boundary
end
