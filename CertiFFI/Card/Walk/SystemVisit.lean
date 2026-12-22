/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.FormReplay
public import CertiFFI.Card.Walk.SystemDecode
public import CertiFFI.Card.Walk.OpStep

/-! Site certificates for the one-cycle system leaves, before the enclosing
region has restored DIT and SSBS. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std (State)
open Region
set_option autoImplicit false

theorem SysOp.plain (op : SysOp) : op.word.extractLsb' 12 20 ≠ 0xD69F0#20 := by
  cases op with
  | sb => decide +kernel
  | readDit rt => exact (by decide +kernel :
      ∀ i, (SysOp.readDit i).word.extractLsb' 12 20 ≠ 0xD69F0#20) rt
  | writeDit rt => exact (by decide +kernel :
      ∀ i, (SysOp.writeDit i).word.extractLsb' 12 20 ≠ 0xD69F0#20) rt
  | setDit crm => exact (by decide +kernel :
      ∀ i, (SysOp.setDit i).word.extractLsb' 12 20 ≠ 0xD69F0#20) crm
  | setSsbs crm => exact (by decide +kernel :
      ∀ i, (SysOp.setSsbs i).word.extractLsb' 12 20 ≠ 0xD69F0#20) crm

def SystemSite (_ : RunStep) (w : BitVec 32) : Prop :=
  w.extractLsb' 12 20 ≠ 0xD69F0#20 ∧ ∃ op : SysOp, w = op.word

theorem Region.SysRun.systemSites {E : Env} {s t : State} {pc : BitVec 64}
    (run : Region.SysRun E 1 s t) (atPC : At E pc s) (det : OpStep.CodeDet E.code)
    (op : SysOp) (mem : E.code pc op.word) (main : Nat) (k : LinuxK) :
    Sites E main k SystemSite 1 s t := by
  obtain ⟨eq,w,image,cur⟩ := atPC
  have word := det pc w op.word image mem
  subst w
  obtain ⟨_,_,_,path,len,each⟩ := run.path main k
  apply Sites.ofPath path len each
  rintro i hi p ⟨ys,_,_,pre,size⟩ _ _
  have nil : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ys
  cases pre
  exact ⟨op.word,eq ▸ cur,op.plain,op,rfl⟩

end CertiFFI.Card.Walk
end
