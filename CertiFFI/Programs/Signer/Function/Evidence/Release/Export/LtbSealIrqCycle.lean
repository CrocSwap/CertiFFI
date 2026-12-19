/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqCycleProjection
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqBase
public import CertiFFI.Card.Execution.Release.Export.SveObserver
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.InterruptCfg
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] The IRQ cycle from `stQ` (lane W, post-seal, part 2)

`irqCycle`: from `LtbSealIrqWitness.stQ` (the lessThanBit entry state with an IRQ pending) the Sail
top-level cycle takes the IRQ. `TGE = 1`, so the physical IRQ goes to EL2 and `PSTATE.I` does not
mask it at EL0; `cycleDraws` and `TakePendingInterrupts` are evaluated by the kernel on `stQ`
(`takeChk_ok`). The cycle lands at EL2 in the IRQ vector slot (PC bits 8:7 = 1); the saved user
context (ELR, SPSR) and every user register are `stS`'s (`projRegs`, SPSR's DIT/SSBS/BTYPE/IL); the
EL0 configuration and the memory are `stS`'s (`InterruptCfg.cfgAt_of_interrupt` on the `S3Interrupt`
receipt). This is the `EntryStep` of the TrustV witness's own step (D1960).
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqCycle
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

theorem projRegs_of_projEq {a b : State} (h : projEq a b = true) : projRegs a = projRegs b := by
  simp only [projEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpc, hsp⟩, hg⟩, hv⟩, hfc⟩, hfs⟩, hrw⟩, hro⟩, hn⟩, hz⟩, hc⟩, hvv⟩ := h
  have hgpr : (projRegs a).gpr = (projRegs b).gpr := by
    funext i; simp only [projRegs, hg]
  have hvl : (projRegs a).vlow = (projRegs b).vlow := funext hv
  cases ha : projRegs a
  cases hb : projRegs b
  rw [ha, hb] at hpc hsp hgpr hvl hfc hfs hrw hro hn hz hc hvv
  simp_all

/-- The facts the irq cycle's result is checked against (one kernel evaluation). -/
private def takenOk (t : State) : Bool :=
  decide (t.regs.PSTATE.EL = 2#2) && decide (t.regs._PC.extractLsb' 7 2 = 1#2) &&
  decide (Register.HCR_EL2.get t.regs = Register.HCR_EL2.get stQ.regs) &&
  projEq t stS &&
  decide ((spsrAt t.regs).extractLsb' 24 1 = stS.regs.PSTATE.DIT) &&
  decide ((spsrAt t.regs).extractLsb' 12 1 = stS.regs.PSTATE.SSBS) &&
  decide ((spsrAt t.regs).extractLsb' 10 2 = stS.regs.PSTATE.BTYPE) &&
  decide ((spsrAt t.regs).extractLsb' 20 1 = stS.regs.PSTATE.IL)

private def takeChk : Bool :=
  match cycleDraws stQ with
  | .ok r s => (match TakePendingInterrupts r s with
      | .error (.User (.Error_ExceptionTaken ())) t => takenOk t
      | _ => false)
  | _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem takeChk_ok : takeChk = true := by decide +kernel

private theorem taken : ∃ req t, cycleDraws stQ = .ok req stQ ∧
    TakePendingInterrupts req stQ = .error (.User (.Error_ExceptionTaken ())) t ∧
    takenOk t = true := by
  have h := takeChk_ok
  unfold takeChk at h
  split at h
  · rename_i r s hd
    have hs := IsaWitness.Std.UserView.cycleDraws_state hd
    subst hs
    split at h
    · rename_i t ht
      exact ⟨r, t, hd, ht, h⟩
    · cases h
  · cases h

/-- **The irq cycle at `stQ`.** The Sail top-level cycle from `stQ` takes the pending IRQ: it lands
at EL2 in the IRQ vector slot; the saved user context (ELR, SPSR) and every user register are
`stS`'s; the EL0 configuration and the memory are `stS`'s. -/
theorem irqCycle : ∃ t, (∀ (real : Type) [SailReal real],
      (__TopLevel (real := real) () : SailM Unit) stQ = .ok () t) ∧
    t.regs.PSTATE.EL = 2#2 ∧ t.regs._PC.extractLsb' 7 2 = 1#2 ∧
    projRegs t = projRegs stS ∧
    (spsrAt t.regs).extractLsb' 24 1 = stS.regs.PSTATE.DIT ∧
    (spsrAt t.regs).extractLsb' 12 1 = stS.regs.PSTATE.SSBS ∧
    (spsrAt t.regs).extractLsb' 10 2 = stS.regs.PSTATE.BTYPE ∧
    (spsrAt t.regs).extractLsb' 20 1 = stS.regs.PSTATE.IL ∧
    (∀ va, cfgAt t va = cfgAt stS va) ∧ t.mem = stS.mem := by
  obtain ⟨req, t, draw, tk, ok⟩ := taken
  simp only [takenOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hel, hpc⟩, hhcr⟩, hproj⟩, hdit⟩, hssbs⟩, hbt⟩, hil⟩ := ok
  have noNmi : featureAt stQ.regs .FEAT_NMI = false := by decide +kernel
  have noTme : featureAt stQ.regs .FEAT_TME = false := by decide +kernel
  have ras : featureAt stQ.regs .FEAT_RAS = true := by decide +kernel
  have rme : featureAt stQ.regs .FEAT_RME = false := by decide +kernel
  have edscr :
      (Register._EDSCR.get stQ.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
    decide +kernel
  have entryCfg : Exception.EntryLivenessConfig stQ.regs := chip.intCfg.1
  rcases IsaWitness.ModelIface.Arch.S3Interrupt.Facts.takePendingInterrupts_transported_arch
      stQ req user off entryCfg noNmi noTme ras edscr with
    ⟨u, ok', _⟩ | ⟨u, el', rec, offs, tk', cls, levels, uel, receipt, far, _⟩
  · rw [tk] at ok'; cases ok'
  rw [tk] at tk'
  cases tk'
  have outcome : InterruptOutcome (ExceptionClass.ofException rec.exceptype) stQ t :=
    ⟨el', rec, stQ.regs._PC, offs, levels, rfl, uel, receipt, fun h => by rw [far] at h; cases h⟩
  have view := IsaWitness.Std.Leak.AtEL.IrqCfg.cfgAt_of_interrupt outcome el nRW rme regime
    (by rw [hel]; decide) hhcr
  refine ⟨t, fun real _ => IsaWitness.Std.SveV1.topLevelOfInterrupt off draw tk, hel, hpc,
    projRegs_of_projEq hproj, hdit, hssbs, hbt, hil, fun va => ?_, ?_⟩
  · rw [view.1 va, cfgAt_stQ]
  · rw [view.2, mem_stQ]

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqCycle
end
