/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunReachExec
public import CertiFFI.Card.Interrupt.Template
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsDefs

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.SveV1 IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.TwoRunReachExec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

open SimdAccess

private theorem sysControls {entry s m : State} {c : Translate.Cfg}
    (tpl : Template entry s) (frame : ReachFrame s m c) :
    el2Sites m.regs = el2Sites entry.regs ∧
    (FgtTpidrOff entry.regs → FgtTpidrOff m.regs) := by
  have early := congrArg Regs.FeatureImpl (tpl.fields (.field .FeatureImpl) (by decide +kernel))
  have late := congrArg Regs.FeatureImpl (frame.agree (ls := [.field .FeatureImpl])
    (by decide +kernel) _ (.head _))
  change s.regs.FeatureImpl = entry.regs.FeatureImpl at early
  change s.regs.FeatureImpl = m.regs.FeatureImpl at late
  have eq (x : Feature) : featureAt m.regs x = featureAt entry.regs x := by
    unfold featureAt
    rw [← late,early]
  have same (i : Bank_BitVec_64) (mem : Loc.bBitVec_64 i ∈ templateFields)
      (dis : ∀ x ∈ reachFp, x.overlaps (.bBitVec_64 i) = false) :
      m.regs.bank_BitVec_64 i = entry.regs.bank_BitVec_64 i := by
    have a := congrArg (fun r : Regs => r.bank_BitVec_64 i) (tpl.fields _ mem)
    have b := congrArg (fun r : Regs => r.bank_BitVec_64 i)
      (frame.agree (ls := [.bBitVec_64 i]) (by simpa) _ (.head _))
    simp [Loc.copy,RegMap.set] at a b
    exact b.symm.trans a
  have scr : Register.SCR_EL3.get m.regs = Register.SCR_EL3.get entry.regs :=
    same .SCR_EL3 (by decide +kernel) (by decide +kernel)
  have hcr : Register.HCR_EL2.get m.regs = Register.HCR_EL2.get entry.regs :=
    same .HCR_EL2 (by decide +kernel) (by decide +kernel)
  simp only [el2Sites,FgtTpidrOff,el2At,hasEL2,hasEL3,nonSecure,secureEL2,
    secureEL2Allowed,eq,scr,hcr]
  exact ⟨rfl,id⟩

/-- The two MRS reads have matching draw sites and TLS inputs.
The no-trap condition is needed only at the entry. -/
theorem decoderSys {P : VA → Prop} {p : RunStep} {k l : LinuxK}
    {s r a entry : State} {c d : Translate.Cfg}
    (start : OpenStart P k p l s)
    (ctrl : Template entry (resetSeeV42 p.pre)) (ctrl' : Template entry (resetSeeV42 s))
    (left : ReachFrame (resetSeeV42 p.pre) r c) (right : ReachFrame (resetSeeV42 s) a d)
    (trap : FgtTpidrOff (seeReset entry).regs) :
    el2Sites r.regs = el2Sites a.regs ∧
    Register.TPIDR_EL0.get r.regs = Register.TPIDR_EL0.get a.regs ∧
    FgtTpidrOff r.regs ∧ FgtTpidrOff a.regs := by
  obtain ⟨ls,lt⟩ := sysControls ctrl left
  obtain ⟨rs,rt⟩ := sysControls ctrl' right
  refine ⟨ls.trans rs.symm,?_,lt trap,rt trap⟩
  have user := congrArg OSWitness.Machine.UserRegs.toUserRegs start.saved.regs
  have regs := left.projected.trans (user.trans right.projected.symm)
  exact congrArg UserView.UserRegs.tlsRW regs

end CertiFFI.Card.Interrupt
end
