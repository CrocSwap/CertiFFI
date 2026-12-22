/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Visit

/-! Carry a relational postcondition through a returned child call. The
state witnessing the relation and the caller's resumed endpoint coincide
by determinism at the recorded length, even for nonfunctional results. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Assembly
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Return CertiFFI.Card.Entry.CallSafety.Rows
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Machine OSWitness.Linux
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The ABI need not preserve NZCV. No incoming flag equation survives
this projection. The relational post still describes the entire state. -/
def returnedSnap (d : State) : StateSnap :=
  ⟨d.regs.gpr,d.regs.SP_EL0,none,el0ReadByte? (seeReset d)⟩

def Outcome (E : Env) (n : Nat) (R : State → State → Prop)
    (v : State) (out : StateSnap) : Prop :=
  ∃ d, Run E n v d ∧ R v d ∧ out = returnedSnap d

variable {E : Env} {n k i : Nat} {target resume pc : VA} {plan : AccessPlan}
  {scope : VA → Prop} {s₀ src u dst : State} {t out : StateSnap}
  {R : State → State → Prop} {c : Context} {r : Row} {A : State → Prop}
  {p : Prefix E k pc s₀ t u}

theorem returnedBody (body : ∀ v, A v → At E target v →
    ∃ d, Run E n v d ∧ At E resume d ∧ R v d ∧ Recorded plan E scope n v d) :
    ∀ v, A v → RecordedContractN plan E scope n target resume
      (fun x => x = v) (holds v (Outcome E n R v)) := by
  rintro v pre _ start rfl
  obtain ⟨d,run,stop,post,log⟩ := body _ pre start
  exact ⟨d,run,stop,⟨returnedSnap d,⟨d,run,post,rfl⟩,
    run.walk,rfl,rfl,True.intro,fun _ _ => rfl⟩,log⟩

theorem Visit.endpoint (h : Visit c r i p plan scope (n+1) A (Outcome E n R) src dst out)
    (kernel : LinuxK) : R src dst ∧ out = returnedSnap dst := by
  obtain ⟨d,run,post,eq⟩ := h.post
  have actual : Run E n src dst := h.run
  have localRun : Prefix E n (pc+4#64) src out dst :=
    ⟨actual.toSysRun,h.resumed.next.cursor,actual.walk,h.resumed.next.snap.2⟩
  have same := localRun.unique kernel run.toSysRun
  subst d
  exact ⟨post,eq⟩

end CertiFFI.Card.Entry.CallSafety.Assembly
end
