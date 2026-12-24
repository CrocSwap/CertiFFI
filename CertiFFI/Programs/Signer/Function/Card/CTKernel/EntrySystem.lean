/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.SystemVisit
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntrySites

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std (State)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
set_option autoImplicit false

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {r : LaunchRecord} {k : LinuxK} {s t entry : State}

def systemWord (_ : RunStep) (w : BitVec 32) : Prop :=
  ∃ op : SysOp, w = op.word

/-- Keep the original entry state while converting one system leaf,
even before the enclosing walk restores the system registers. -/
theorem entrySystemSites {E : Env} {pc : BitVec 64}
    (run : SysRun E 1 s t) (atPC : At E pc s) (det : OpStep.CodeDet E.code)
    (op : SysOp) (mem : E.code pc op.word) :
    Sites E r.main k (EntrySite entry L a systemWord) 1 s t :=
  (run.systemSites atPC det op mem r.main k).map fun _ _ h => ⟨h.1,.inr h.2⟩

/-- The same hardware profile supplies the ordinary and system decoder proofs. -/
theorem ReturnSites.systemForms
    (sites : ReturnSites r L a (imageEnv L a img) k s systemWord)
    (core : OnCore s) (dis : CtSignDisjoint L a) (start : s.regs.PSTATE.BTYPE = 0#2) :
    ReturnForms r L a (imageEnv L a img) k s := by
  apply sites.forms core dis start
  obtain ⟨_,chip⟩ := core
  exact fun _ _ => liveSystemForm chip

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
