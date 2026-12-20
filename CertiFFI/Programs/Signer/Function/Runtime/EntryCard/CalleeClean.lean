/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.TableClean
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CalleeFetch

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open CertiFFI.Card.Walk (cycleEdge)
open IsaWitness.Std (State)
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false
set_option maxRecDepth 40000

variable {r : LaunchRecord} {P : VA → Prop} {k : LinuxK} {s : State} {i : Nat} {p : RunStep}

theorem XA.clean {e : Alloc.Ent} (x : XA r P e k s)
    (cur : (allocTable e).At s i p.pre) (edge : cycleEdge r.main k p .user k)
    (load : i ∈ [10,13,15,17,18,24,25]) :
    ∀ v : VA, Untagged v → userMem p.pre v = userMem p.post v := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at load
  rcases load with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tableClean (AllocSite.step10 x) cur edge rfl
  · exact tableClean (AllocSite.step13 x) cur edge rfl
  · exact tableClean (AllocSite.step15 x) cur edge rfl
  · exact tableClean (AllocSite.step17 x) cur edge rfl
  · exact tableClean (AllocSite.step18 x) cur edge rfl
  · exact tableClean (AllocSite.step24 x) cur edge rfl
  · exact tableClean (AllocSite.step25 x) cur edge rfl

theorem XF.clean {e : FreeObj.Ent} (x : XF r P e k s)
    (cur : (freeTable e).At s i p.pre) (edge : cycleEdge r.main k p .user k)
    (load : i ∈ [0,12,15,16,18,22,23]) :
    ∀ v : VA, Untagged v → userMem p.pre v = userMem p.post v := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at load
  rcases load with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tableClean (FreeSite.step0 x) cur edge rfl
  · exact tableClean (FreeSite.step12 x) cur edge rfl
  · exact tableClean (FreeSite.step15 x) cur edge rfl
  · exact tableClean (FreeSite.step16 x) cur edge rfl
  · exact tableClean (FreeSite.step18 x) cur edge rfl
  · exact tableClean (FreeSite.step22 x) cur edge rfl
  · exact tableClean (FreeSite.step23 x) cur edge rfl

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
