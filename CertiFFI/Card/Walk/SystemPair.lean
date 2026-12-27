/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.SystemDecode
public import CertiFFI.Card.Interrupt.RegPair

/-! System decoder outputs agree on the observed registers. The proof
compares neither hidden event logs nor the two choice counters. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.SysOp
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.System.Missing11
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 30000

variable {obs : List Loc} {r a b z : State}

private theorem see (closed : ClosedWrites obs replayWrites) (eq : Agree obs r.regs a.regs)
    (i : Int) : RegPair obs replayWrites r.regs a.regs
      {r with regs := Register.SEE.set i r.regs} {a with regs := Register.SEE.set i a.regs} := by
  apply (RegPair.start (r := r) (a := a) replayWrites eq).update closed
    (g := fun _ => Register.SEE.set i) (fp := [.bInt .SEE])
  · exact fun _ => IsaWitness.Release.Export.CycleKeepsUser.seeSet_restore i
  · exact by decide +kernel
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    simp [Loc.copy,Register.SEE,Regs.ref_Int,RegMap.set]

private theorem setDitPair {r₀ a₀ : Regs}
    (h : RegPair obs replayWrites r₀ a₀ r a) (closed : ClosedWrites obs replayWrites)
    (d : BitVec 1) : RegPair obs replayWrites r₀ a₀
      {r with regs.PSTATE.DIT := d} {a with regs.PSTATE.DIT := d} := by
  exact h.update closed (g := fun _ q => { q with PSTATE.DIT := d })
    (fun _ => KitEnvelopeSys.dit_frame_regs d) (by decide +kernel)
    (by intro l hl; obtain rfl := List.mem_singleton.mp hl; rfl)

private theorem setSsbsPair {r₀ a₀ : Regs}
    (h : RegPair obs replayWrites r₀ a₀ r a) (closed : ClosedWrites obs replayWrites)
    (d : BitVec 1) : RegPair obs replayWrites r₀ a₀
      {r with regs.PSTATE.SSBS := d} {a with regs.PSTATE.SSBS := d} := by
  exact h.update closed (g := fun _ q => { q with PSTATE.SSBS := d })
    (fun _ => KitEnvelopeSys.ssbs_frame_regs d) (by decide +kernel)
    (by intro l hl; obtain rfl := List.mem_singleton.mp hl; rfl)

private theorem put {r₀ a₀ : Regs} (h : RegPair obs replayWrites r₀ a₀ r a)
    (closed : ClosedWrites obs replayWrites) (rt : BitVec 5) (v : BitVec 64) :
    RegPair obs replayWrites r₀ a₀ {r with regs := AddSubShift.writeX64 rt v r.regs}
      {a with regs := AddSubShift.writeX64 rt v a.regs} := by
  unfold AddSubShift.writeX64
  split
  · exact h
  have dst : rt.toNat < 31 := by omega
  let i : Fin 31 := ⟨rt.toNat,dst⟩
  apply h.update closed
    (g := fun _ x => {x with gpr := x.gpr.setIfInBounds rt.toNat v}) (fp := [.gpr i])
  · intro _ x
    cases x
    simp only [Footprint.restore,List.foldl_cons,List.foldl_nil,Loc.copy]
    congr 1
    apply Vector.ext
    intro j hj
    by_cases e : j = rt.toNat
    · subst j; simp [i]
    · simp [i,Vector.getElem_set_ne,Ne.symm e]
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact (by decide +kernel : ∀ i : Fin 31, Loc.gpr i ∈ replayWrites) i
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    simp only [Loc.copy]
    congr 1
    apply Vector.ext
    intro j hj
    by_cases e : j = rt.toNat
    · subst j; simp [i]
    · simp [i,Vector.getElem_set_ne,Ne.symm e]

theorem pair (op : SysOp) (closed : ClosedWrites obs replayWrites)
    (eq : Agree obs r.regs a.regs) (dit : r.regs.PSTATE.DIT = a.regs.PSTATE.DIT)
    (gpr : r.regs.gpr = a.regs.gpr)
    (left : b.regs = op.update r.regs) (right : z.regs = op.update a.regs) :
    RegPair obs replayWrites r.regs a.regs b z := by
  suffices h : RegPair obs replayWrites r.regs a.regs
      {r with regs := op.update r.regs} {a with regs := op.update a.regs} by
    constructor
    · rw [left,right]; exact h.agree
    · rw [left]; exact h.left
    · rw [right]; exact h.right
    · rw [left,right]; exact h.written
  cases op with
  | sb => exact see closed eq _
  | readDit rt =>
    simp only [update,dit]
    exact put (see closed eq Mrs.form.seeIndex) closed rt _
  | writeDit rt =>
    have rd : AddSubShift.rd64 rt r.regs = AddSubShift.rd64 rt a.regs := by
      simp only [AddSubShift.rd64,gpr]
    dsimp only [update]
    rw [rd]
    exact setDitPair (see closed eq Msr.form.seeIndex) closed
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (AddSubShift.rd64 rt a.regs) 24]))
  | setDit crm => exact setDitPair (see closed eq MsrImmediate.form.seeIndex) closed (BitVec.access crm 0)
  | setSsbs crm => exact setSsbsPair (see closed eq MsrImmediate.form.seeIndex) closed (BitVec.access crm 0)

end CertiFFI.Card.Walk.SysOp
end
