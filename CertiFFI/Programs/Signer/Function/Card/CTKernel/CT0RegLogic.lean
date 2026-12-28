/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RegMul
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0StackReg

open IsaWitness.Release.Export.KitL1 (logicalImm_prog logical_cases)
open IsaWitness.Release.Export.SvebM1b (bitfield_prog btiCases_shape guardedCases_shape)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Reg
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun IsaWitness.Forms IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (EndCore)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open CT0KernelEnv CT0ScIsZero
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

open KitL1
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
  {f g : Nat → Bool}

theorem eorShift (x : Impl.Forms.LogicalShift.Eor.Fields)
    (good : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Eor.operands x) = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.LogicalShift.Eor.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.LogicalShift.Eor.form Impl.Forms.LogicalShift.Eor.data rfl
  refine paired_of_shape (sites := [3957]) hv (by intro h; cases h) (by decide) rfl x
    (logical_cases .LogicalOp_EOR false false Impl.Forms.LogicalShift.Eor.operands x _ _ good Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  unfold Impl.Forms.LogicalShift.writeResult at eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

theorem bfm (x : Forms.MaskImmediate.Fields)
    (nr : Forms.Bitfield.rejectsBeforeBti x = false)
    (hw : Forms.Bitfield.wrongFields x = false) (hm : (Forms.Bitfield.masks x).isSome = true)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.Bitfield.Bfm.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.Bitfield.Bfm.form Forms.Bitfield.Bfm.data rfl
  refine paired_of_shape (sites := []) hv (by intro h; cases h) (by decide) rfl x
    (guardedCases_shape _ _ _ _ x nr _ _ _ (bitfield_prog false false x hw hm) Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  unfold Forms.Bitfield.writeResult at eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

theorem orrImm (x : Impl.Forms.MaskImmediate.Fields)
    (nr : Impl.Forms.LogicalImm.rejectsBeforeBti x = false)
    (hw : Impl.Forms.LogicalImm.wrongWidth x = false)
    (hm : (Impl.Forms.LogicalImm.masks x).isSome = true) (dst : x.Rd.toNat < 31)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.LogicalImm.Orr.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.LogicalImm.Orr.form Impl.Forms.LogicalImm.Orr.data rfl
  refine paired_of_shape (sites := [3943]) hv (by intro h; cases h) (by decide) rfl x
    (guardedCases_shape _ _ _ _ x nr _ _ _ (logicalImm_prog .LogicalOp_ORR false x hw hm) Rat)
    mono (dstSecret _ dst secret) ?_
  intro r0 s t h eq
  unfold Impl.Forms.LogicalImm.resultRegs at eq
  exact endDst h x.Rd dst _ eq

theorem eorImm (x : Impl.Forms.MaskImmediate.Fields)
    (nr : Impl.Forms.LogicalImm.rejectsBeforeBti x = false)
    (hw : Impl.Forms.LogicalImm.wrongWidth x = false)
    (hm : (Impl.Forms.LogicalImm.masks x).isSome = true) (dst : x.Rd.toNat < 31)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.LogicalImm.Eor.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.LogicalImm.Eor.form Impl.Forms.LogicalImm.Eor.data rfl
  refine paired_of_shape (sites := [3943]) hv (by intro h; cases h) (by decide) rfl x
    (guardedCases_shape _ _ _ _ x nr _ _ _ (logicalImm_prog .LogicalOp_EOR false x hw hm) Rat)
    mono (dstSecret _ dst secret) ?_
  intro r0 s t h eq
  unfold Impl.Forms.LogicalImm.resultRegs at eq
  exact endDst h x.Rd dst _ eq

theorem extr (x : Forms.Extract.Extr.Fields)
    (good : Forms.Extract.bad (Forms.Extract.Extr.operands x) = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.Extract.Extr.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.Extract.Extr.form Forms.Extract.Extr.data rfl
  refine paired_of_shape (sites := []) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (by
      simp only [Forms.Extract.execSpec, Forms.Extract.execProg, good, Bool.false_eq_true, ite_false]
      rfl) Rat) mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

theorem lsrv (x : Forms.VariableShift.Lsrv.Fields)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.VariableShift.Lsrv.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.VariableShift.Lsrv.form Forms.VariableShift.Lsrv.data rfl
  refine paired_of_shape (sites := []) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ rfl Rat) mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

theorem andsShift (x : Impl.Forms.LogicalShift.Ands.Fields)
    (good : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Ands.operands x) = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.LogicalShift.Ands.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.LogicalShift.Ands.form Impl.Forms.LogicalShift.Ands.data rfl
  refine paired_of_shape (sites := [3957]) hv (by intro h; cases h) (by decide) rfl x
    (logical_cases .LogicalOp_AND false true Impl.Forms.LogicalShift.Ands.operands x _ _ good Rat)
    mono (withFlags (disjointWrite _ secret)) ?_
  intro r0 s t h eq
  unfold Impl.Forms.LogicalShift.writeResult at eq
  exact endFlags h x.Rd _ _ eq


open CertiFFI.Card.Walk.Listing

def checkLogic (g : Nat → Bool) (op : Op) : Bool :=
  match op with
  | .eorShift x => !Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Eor.operands x) && g x.Rd.toNat
  | .bfm x => !Forms.Bitfield.rejectsBeforeBti x && !Forms.Bitfield.wrongFields x &&
      (Forms.Bitfield.masks x).isSome && g x.Rd.toNat
  | .orrImm x => !Impl.Forms.LogicalImm.rejectsBeforeBti x && !Impl.Forms.LogicalImm.wrongWidth x &&
      (Impl.Forms.LogicalImm.masks x).isSome && decide (x.Rd.toNat < 31) && g x.Rd.toNat
  | .eorImm x => !Impl.Forms.LogicalImm.rejectsBeforeBti x && !Impl.Forms.LogicalImm.wrongWidth x &&
      (Impl.Forms.LogicalImm.masks x).isSome && decide (x.Rd.toNat < 31) && g x.Rd.toNat
  | .extr x => !Forms.Extract.bad (Forms.Extract.Extr.operands x) && g x.Rd.toNat
  | .lsrv x => g x.Rd.toNat
  | .andsShift x => !Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Ands.operands x) && g x.Rd.toNat
  | _ => checkMul g op

theorem checkedLogic (mono : ∀ i, f i = true → g i = true)
    (op : Op) (h : checkLogic g op = true) : Paired op.encode f g := by
  unfold checkLogic at h
  split at h <;> try simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  · exact eorShift _ h.1 mono h.2
  · exact bfm _ h.1.1.1 h.1.1.2 h.1.2 mono h.2
  · exact orrImm _ h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 mono h.2
  · exact eorImm _ h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 mono h.2
  · exact extr _ h.1 mono h.2
  · exact lsrv _ mono h
  · exact andsShift _ h.1 mono h.2
  · exact checkedMul mono _ h

theorem adrpPublic (x : Forms.AddressRelative.Adrp.Fields) (f : Nat → Bool) :
    Paired (Forms.AddressRelative.Adrp.data.encode x) f f := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.AddressRelative.Adrp.form Forms.AddressRelative.Adrp.data rfl
  refine CT0StackReg.pairedPublic (sites := []) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ rfl Rat) ?_ ?_
  · intro r t h
    have e := congrArg (fun q : Regs => q._PC) (h (.field ._PC) (kernelPub_pc f))
    have pc : r._PC = t._PC := e
    simp only [Forms.AddressRelative.value, pc]
    exact CT0StackReg.writeXAgree _ _ h
  intro r0 s t h eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Reg
end
