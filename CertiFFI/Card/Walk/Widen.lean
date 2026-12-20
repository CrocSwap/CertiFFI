/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Inverted

/-! A successful instruction in a restricted inventory still runs the
same case with the same decoded fields in the full inventory. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false

variable {inv : InventoryWitnesses} (sub : ∀ f W, inv f = some W → fullInventory f = some W)
  {w : BitVec 32} {d : DecodedForm inv}

def widen (d : DecodedForm inv) : DecodedForm fullInventory :=
  ⟨d.form,d.witness,sub _ _ d.inInv,d.fields⟩

theorem widenFirst (h : classify inv w = some d) :
    classify fullInventory w = some (widen sub d) := by
  unfold classify at h ⊢
  split at h
  · cases h
  rename_i f hf
  split at h
  · cases h
  rename_i W hW
  split at h
  · rename_i hm
    cases h
    split
    · rename_i hn
      rw [sub f W hW] at hn
      cases hn
    · rename_i W' hW'
      cases (sub f W hW).symm.trans hW'
      rw [dite_eq_left hm]
      rfl
  · cases h

theorem widenAbove {see : Int} (h : classifyAbove inv see w = some d) :
    classifyAbove fullInventory see w = some (widen sub d) := by
  unfold classifyAbove at h ⊢
  split at h
  · cases h
  rename_i f hf
  split at h
  · cases h
  rename_i W hW
  split at h
  · rename_i hm
    cases h
    split
    · rename_i hn
      rw [sub f W hW] at hn
      cases hn
    · rename_i W' hW'
      cases (sub f W hW).symm.trans hW'
      rw [dite_eq_left hm]
      rfl
  · cases h

theorem widenExec {a e : State} {cs : Case d.witness.spec.Fields}
    (h : ExecForm Rat inv w a e d cs) :
    ExecForm Rat fullInventory w a e (widen sub d) cs := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with ⟨cl,eq⟩ | ⟨d0,c0,x,cl,mem,ctx,run,see,above,fl⟩
  · exact .inl ⟨widenFirst sub cl,eq⟩
  exact .inr ⟨widen sub d0,c0,x,widenFirst sub cl,mem,ctx,run,see,widenAbove sub above,fl⟩

include sub in
open ArmFull ArmFull.Functions in
theorem ranOfCycle {s t : State} (cycle : UserCycle Rat inv s t)
    (word : ∀ v f, __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64,v) f → v = w) :
    ∃ a e b d cs, Ran s t w a e b d cs := by
  cases cycle.2.1 with
  | exc cls h => exact absurd h (cycle.2.2.1 cls)
  | instr v f a e b d cs form fetch reach run done _ =>
    cases word v f fetch
    exact ⟨a,e,b,widen sub d,cs,reach,widenExec sub form,run,done⟩

end CertiFFI.Card.Walk
end
