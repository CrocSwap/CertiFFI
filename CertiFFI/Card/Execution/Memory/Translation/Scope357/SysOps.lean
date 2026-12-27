/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Translation.Scope357.Bits
public import IsaWitness.Release.Export.Memory.Translation.Scope357.Cases

open IsaWitness.Release.Export.Memory.Translation.Scope357 (Scoped safe_call safe_cases safe_eod)
@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Forms.Impl IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Execution.Memory.Translation.Scope357
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

open ArmFull.Functions
private theorem crnImp : ∀ c : BitVec 4, (integer_subrange ((c.toNat : Nat) : Int) 3 0 == 0b1011#4
      ||
    integer_subrange ((c.toNat : Nat) : Int) 3 0 == 0b1111#4) = (c == 11#4 || c == 15#4) := by
      decide +kernel

private theorem op0One : (integer_subrange (1 : Int) 1 0 == 0b01#2 || integer_subrange (1 : Int) 1
      0 == 0b11#2) = true := by
  decide +kernel

private theorem crmGva : ∀ c : BitVec 4, (integer_subrange ((c.toNat : Nat) : Int) 3 0 ==
      0b0100#4) = (c == 4#4) := by
  decide +kernel
private theorem crnGva : ∀ c : BitVec 4, (integer_subrange ((c.toNat : Nat) : Int) 3 0 ==
      0b0111#4) = (c == 7#4) := by
  decide +kernel
private theorem op0Gva : (integer_subrange (1 : Int) 1 0 == 0b01#2) = true := by decide +kernel
private theorem op1Gva : ∀ c : BitVec 3, (integer_subrange ((c.toNat : Nat) : Int) 2 0 == 0b011#3)
      = (c == 3#3) := by
  decide +kernel
private theorem op2Gva : ∀ c : BitVec 3, (integer_subrange ((c.toNat : Nat) : Int) 2 0 == 0b011#3 ||
    integer_subrange ((c.toNat : Nat) : Int) 2 0 == 0b100#3) = (c == 3#3 || c == 4#3) := by
  decide +kernel

/-- `SysImpOut` at `op0 = 1` from the `CRn` field. -/
theorem sysImpOut_of {crn : BitVec 4} (h : (crn == 11#4 || crn == 15#4) = false) :
    SysImpOut 1 ((crn.toNat : Nat) : Int) := by
  unfold SysImpOut; rw [op0One, crnImp, h]; rfl

/-- `SysTagZeroOut` at `op0 = 1` from the fields. -/
theorem sysTagZeroOut_of {op1 op2 : BitVec 3} {crn crm : BitVec 4}
    (h : (op1 == 3#3 && crn == 7#4 && crm == 4#4 && (op2 == 3#3 || op2 == 4#3)) = false) :
    SysTagZeroOut 1 ((op1.toNat : Nat) : Int) ((crn.toNat : Nat) : Int) ((crm.toNat : Nat) : Int)
      ((op2.toNat : Nat) : Int) := by
  unfold SysTagZeroOut
  rw [crmGva, crnGva, op0Gva, op1Gva, op2Gva]
  revert h
  cases (op1 == 3#3) <;> cases (crn == 7#4) <;> cases (crm == 4#4) <;> cases (op2 == 3#3 || op2 ==
      4#3) <;> simp


theorem sys_scoped : Scoped Sys.data := by
  refine safe_cases Sys.body _ _ Sys.encode ?_
  intro b x h
  have imp := h.1.1
  unfold Sys.encode at imp
  rw [impDefSysWord_sys _ (.inl rfl)] at imp
  have zero := h.1.2.2
  have tag : (x.op1 == 3#3 && x.crn == 7#4 && x.crm == 4#4 &&
      (x.op2 == 3#3 || x.op2 == 4#3)) = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    exact Bool.false_ne_true (zero.symm.trans (sysTagZeroWord_sys _ _ _ _ _ bad))
  apply safe_eod
  refine safe_call (fun _ => ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩) ?_
  intro _
  exact safe_call (fun _ => ⟨⟨⟨sysImpOut_of imp, sysTagZeroOut_of tag⟩, trivial⟩, trivial⟩)
    (fun _ _ => trivial)

theorem sysl_scoped : Scoped Sysl.data := by
  refine safe_cases Sysl.body _ _ Sysl.encode ?_
  intro b x h
  have imp := h.1.1
  unfold Sysl.encode at imp
  rw [impDefSysWord_sys _ (.inr (.inl rfl))] at imp
  apply safe_eod
  refine safe_call (fun _ => ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩) ?_
  intro _
  exact safe_call (fun _ => ⟨⟨⟨sysImpOut_of imp, trivial⟩, trivial⟩, trivial⟩) (fun _ _ => trivial)

theorem sysp_scoped : Scoped Sysp.data := by
  refine safe_cases Sysp.body _ _ Sysp.encode ?_
  intro b x h
  have imp := h.1.1
  unfold Sysp.encode at imp
  rw [impDefSysWord_sys _ (.inr (.inr rfl))] at imp
  unfold Sysp.body
  intro G
  refine ⟨safe_eod b ?_ _, safe_eod (p := undefinedExit) b (fun _ => trivial) _⟩
  split
  · exact fun _ => trivial
  refine safe_call (fun _ => ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩) ?_
  intro _
  exact safe_call (fun _ => ⟨⟨⟨sysImpOut_of imp, trivial⟩, trivial⟩, trivial⟩) (fun _ _ => trivial)

end CertiFFI.Card.Execution.Memory.Translation.Scope357
