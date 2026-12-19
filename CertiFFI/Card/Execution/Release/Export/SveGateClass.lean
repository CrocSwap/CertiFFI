/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveEsr
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Trap
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.Release.Export.SveV1.Step

public section
open IsaWitness
open CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open UserView Exception IsaWitness.Std.Release Cycle Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier

private theorem gateClass [ec : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts]
    [feat : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts]
    {x z s : State} {i : Int} {rec : ExceptionRecord}
    (phase : CycleExecReady x) (latch : ThisInstrA64 x.regs)
    (regs : s.regs = Register.SEE.set i x.regs)
    (levels : z.regs.PSTATE.EL = EL1 ∨ z.regs.PSTATE.EL = EL2)
    (which : rec.exceptype = .Exception_BranchTarget ∨ rec.exceptype = .Exception_SVEAccessTrap ∨
      rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∨ rec.exceptype = .Exception_Uncategorized)
    (receipt : Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec x.regs._PC 0 s z) :
    ((Boundary.entryEsr z).toNat >>> 26) % 64 ≠ 0x24 := by
  have distinct : ∃ n, ecLower rec.exceptype = some n ∧
      (BitVec.ofInt 6 (n : Int)).toNat ≠ 0x24 ∧ reports rec = true := by
    unfold reports
    rcases which with h | h | h | h
    · rw [h]; exact ⟨0x0d, rfl, by decide, rfl⟩
    · rw [h]; exact ⟨0x19, rfl, by decide, rfl⟩
    · rw [h]; exact ⟨0x07, rfl, by decide, rfl⟩
    · rw [h]; exact ⟨0, rfl, by decide, rfl⟩
  obtain ⟨n, code, ne, rep⟩ := distinct
  obtain ⟨q, _, reads, _, _, _, _, esr, _⟩ := receipt
  have bank : Boundary.entryEsr z = z.regs.bank_BitVec_64 (esrOf z.regs.PSTATE.EL) := by
    unfold Boundary.entryEsr
    rcases levels with h | h <;> rw [h] <;> rfl
  have user := phase.1.user
  have lower : s.regs.PSTATE.EL.toNat < z.regs.PSTATE.EL.toNat := by
    rw [regs]
    change x.regs.PSTATE.EL.toNat < _
    rw [user.el0]; rcases levels with h | h <;> rw [h] <;> decide
  have mode := feat.usingAArch32_false s (by rw [regs]; exact user.aarch64)
    (by
        rw [regs]; apply Bool.or_eq_true_iff.mpr; left
        apply Bool.or_eq_true_iff.mpr; left
        exact Bool.or_eq_true_iff.mpr (.inl user.aa64el0))
  have enc : s.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [regs]; change x.regs.__ThisInstrEnc ≠ _
    rw [show x.regs.__ThisInstrEnc = .__A64 from latch]; intro h; cases h
  obtain ⟨_, actual, _⟩ := ec.exceptionClassLowerV2 _ n _ s code lower mode enc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, query, _⟩ := reads
  obtain ⟨_, ok, _⟩ := query rep
  have same : entryExc z.regs.PSTATE.EL rec q.nv2 = rec := by
    rcases levels with h | h <;> simp [entryExc, h, EL1, EL2]
  rw [same] at ok
  rw [ok] at actual
  have hq : q.ec = (n : Int) := by
    injection actual with eq
    exact congrArg Prod.fst eq
  rw [bank, esr rep, esrValue_class, hq]
  exact ne

theorem gateNotAbort {s z : State} {i j : Int} {va : BitVec 64} {acc : AccessDescriptor}
    (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (gate : SveGateReceipt (Register.SEE.set i s.regs) z)
    (abort : SveAbortTrace va acc (Register.SEE.set j s.regs) z) : False := by
  have levels := (abortEntry abort).1
  obtain ⟨f, _, hook, recorded, rec, target, _, _, _, _, rest⟩ := abort
  let x : State := {s with regs := Register.SEE.set j s.regs}
  have seen : CycleExecReady x :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready j phase
  have trace : AbortEntry x.regs z := ⟨f, hook, recorded, rec, target, rest⟩
  have ec := (abortEsr seen enc trace).1
  rcases gate with ⟨el, r, u, regs, kind, _, _, ht, _, entry⟩ | ⟨el, r, u, regs, _, kind, entry⟩
  · subst el
    refine gateClass phase enc regs levels (.inr ?_) entry ec
    exact kind.imp_right (fun h => h.imp_right And.right)
  · have ht : z.regs.PSTATE.EL = el := by
      obtain ⟨_, _, _, _, _, ps, _⟩ := entry
      simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
    subst el
    exact gateClass phase enc regs levels (.inl kind) entry ec

end CertiFFI.Card.Execution.Std.SveV1
