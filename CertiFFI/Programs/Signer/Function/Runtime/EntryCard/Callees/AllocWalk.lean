/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocRound
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocCounts
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocControl
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocFrame
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocReads
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWrites

/-! The warm allocation path from its universal entry contract. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open IsaWitness.Std OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open AllocSite
set_option autoImplicit false

theorem XA.walk {r : LaunchRecord} {P : VA → Prop} {e : Alloc.Ent} {k : LinuxK} {s : State}
    (x : XA r P e k s) :
    ∃ t, (allocTable e).Returned s t ∧ (allocTable e).Row 27 t := by
  apply finish x
  exact (step0 x)
    |>.append (step1 x) |>.append (step2 x) |>.append (step3 x) |>.append (step4 x)
    |>.append (step5 x) |>.append (step6 x) |>.append (step7 x) |>.append (step8 x)
    |>.append (step9 x) |>.append (step10 x) |>.append (step11 x) |>.append (step12 x)
    |>.append (step13 x) |>.append (step14 x) |>.append (step15 x) |>.append (step16 x)
    |>.append (step17 x) |>.append (step18 x) |>.append (step19 x) |>.append (step20 x)
    |>.append (step21 x) |>.append (step22 x) |>.append (step23 x) |>.append (step24 x)
    |>.append (step25 x)

theorem allocProgress : AllocProgress :=
  allocProgress_of fun _ _ _ _ _ x => x.walk

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
