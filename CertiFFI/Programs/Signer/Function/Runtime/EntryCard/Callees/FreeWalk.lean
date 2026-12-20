/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeMove
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeShift
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeControl
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeCompare
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeReads
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeIndexed
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeWrites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeReturn

/-! The direct free path from the universal entry contract. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open IsaWitness.Std OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open FreeSite
set_option autoImplicit false

theorem XF.walk {r : LaunchRecord} {P : VA → Prop} {e : FreeObj.Ent} {k : LinuxK} {s : State}
    (x : XF r P e k s) :
    ∃ t, (freeTable e).Returned s t ∧ (freeTable e).Row 30 t := by
  apply finish x
  exact (step0 x)
    |>.append (step1 x) |>.append (step2 x) |>.append (step3 x) |>.append (step4 x)
    |>.append (step5 x) |>.append (step6 x) |>.append (step7 x) |>.append (step8 x)
    |>.append (step9 x) |>.append (step10 x) |>.append (step11 x) |>.append (step12 x)
    |>.append (step13 x) |>.append (step14 x) |>.append (step15 x) |>.append (step16 x)
    |>.append (step17 x) |>.append (step18 x) |>.append (step19 x) |>.append (step20 x)
    |>.append (step21 x) |>.append (step22 x) |>.append (step23 x) |>.append (step24 x)
    |>.append (step25 x) |>.append (step26 x) |>.append (step27 x) |>.append (step28 x)

theorem freeObjProgress : FreeObjProgress :=
  freeObjProgress_of fun _ _ _ _ _ x => x.walk

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
