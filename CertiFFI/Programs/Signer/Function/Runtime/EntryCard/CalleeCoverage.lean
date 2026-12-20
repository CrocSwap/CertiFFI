/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Visits
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWalk
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeWalk

@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Card.Walk (Visits Table cycleEdge)
open IsaWitness.Std (State)
set_option autoImplicit false

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open OSWitness.Standard
variable {r : LaunchRecord} {P : VA → Prop} {Config : LinuxK → State → Prop}
  {k : LinuxK} {s : State}

theorem XA.coverage {e : Alloc.Ent} (x : XA r P e k s)
    (forms : TableForms (allocTable e) r.main P Config k s) :
    Coverage r.main P Config k s e.g0[30] := by
  obtain ⟨t,ret,_⟩ := x.walk
  exact coverageOfVisits (allocProgress r P e k s x).progress
    (forms.supplied ret.run) ⟨ret.el,ret.pc⟩

theorem XF.coverage {e : FreeObj.Ent} (x : XF r P e k s)
    (forms : TableForms (freeTable e) r.main P Config k s) :
    Coverage r.main P Config k s e.g0[30] := by
  obtain ⟨t,ret,_⟩ := x.walk
  exact coverageOfVisits (freeObjProgress r P e k s x).progress
    (forms.supplied ret.run) ⟨ret.el,ret.pc⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
