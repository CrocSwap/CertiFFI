/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResidencyR
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception IsaWitness.Std.Release
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRB
open CertiFFI.Programs.Signer.Function.Card.LessThanBit

/-- No interrupt was taken before the instruction. -/
def Polled (p : State) : Prop :=
  ∃ req s0 s1, cycleDraws (seeReset p) = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1

/-- Evaluate just the interrupt poll for a concrete witness. -/
noncomputable def pollCheck (p : State) : Bool :=
  match cycleDraws (seeReset p) with
  | .ok r s => match TakePendingInterrupts r s with
    | .ok false _ => true
    | _ => false
  | _ => false

/-- A fetch fault includes the absence of a fetch translation at the actual PC. -/
def FetchExitAt (p t : State) : Prop :=
  Translate.el0FetchPA? (seeReset p) (seeReset p).regs._PC = none ∧
  (∃ (el : BitVec 2), (el = 1#2 ∨ el = 2#2) ∧ t.regs.PSTATE.EL = el ∧
      t.regs.bank_BitVec_64 (elrOf el) = (seeReset p).regs._PC ∧
      t.regs._PC.extractLsb' 7 2 = 0#2 ∧
      Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs ∧
      projRegs t = projRegs (seeReset p) ∧
      (Translate.runVal (TranslationRegime EL0) (seeReset p) = some .Regime_EL20 →
        ∀ x, Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset p) x ∧
          Translate.el0FetchPA? t x = Translate.el0FetchPA? (seeReset p) x) ∧
      ∃ (q0 : State) (q : EntryQ) (d : EntryDraws) (rec : ExceptionRecord),
        q.Reads el rec 0 q0 ∧ t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
        q0.regs.PSTATE.BTYPE = (seeReset p).regs.PSTATE.BTYPE ∧
        q0.regs.PSTATE.nRW = (seeReset p).regs.PSTATE.nRW ∧
        q0.regs.FeatureImpl = (seeReset p).regs.FeatureImpl ∧
        el = IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled q0).1
          ((Register.HCR_EL2.get (seeReset p).regs).getLsbD 27) false ∧
        el = IsaWitness.Std.Exception.abortTarget
          (IsaWitness.Std.Regime.el2Enabled (seeReset p)).1
          ((Register.HCR_EL2.get (seeReset p).regs).getLsbD 27) false)

/-- A data fault has a mapped instruction and missing load data. -/
def DataExitAt (k : Nat) (p t : State) : Prop :=
  (∀ i < 4, (Translate.el0FetchPA? (seeReset p)
    ((seeReset p).regs._PC + BitVec.ofNat 64 i)).isSome) ∧
  ((k = 0 ∨ k = 1 ∨ k = 12 ∨ k = 15) ∧ ¬ TouchedRes k (seeReset p) ∧
      ∃ (el : BitVec 2) (rec : ExceptionRecord), (el = 1#2 ∨ el = 2#2) ∧
        rec.exceptype = .Exception_DataAbort ∧ t.regs.PSTATE.EL = el ∧
        el = IsaWitness.Std.Exception.abortTarget
          (IsaWitness.Std.Regime.el2Enabled (seeReset p)).1
          ((Register.HCR_EL2.get (seeReset p).regs).getLsbD 27) false ∧
        t.regs.bank_BitVec_64 (elrOf el) = (seeReset p).regs._PC ∧
        t.regs._PC.extractLsb' 7 2 = 0#2 ∧
        Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs ∧
        projRegs t = projRegs (seeReset p) ∧
        (∀ va, Translate.cfgAt t va = Translate.cfgAt (seeReset p) va) ∧
        ∃ (q0 : State) (q : EntryQ) (d : EntryDraws),
          q.Reads el rec 0 q0 ∧ t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
          q0.regs.PSTATE.BTYPE = (seeReset p).regs.PSTATE.BTYPE ∧
          q0.regs.PSTATE.nRW = (seeReset p).regs.PSTATE.nRW ∧
          q0.regs.FeatureImpl = (seeReset p).regs.FeatureImpl)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRB
