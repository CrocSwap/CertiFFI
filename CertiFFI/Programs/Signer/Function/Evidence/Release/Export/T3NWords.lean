/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NWordsDefs
public import CertiFFI.Card.Walk.Pac.Keeps
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NMovz
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit

open IsaWitness.Release.Export.CardCycle (FormRunOkAt)
open IsaWitness.Release.Export.Nop (nop_arm nop_case)
open IsaWitness.Release.Export.S3Rebuild (see_rebuildLocs)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (btiCases_shape btiShape_run regForm_case_run site_bti writeX64_gpr)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp seeSet_restore)
@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.Nop
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Forms.Impl

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.InstrFrame

theorem Initial.arm {w : BitVec 32} (i : Initial w)
    {real : Type} [SailReal real] [SailReal.Laws real] {u : State}
    {c : Cfg} {acc : AccessDescriptor} (H : S3HypFullG fullInventory fullInventory u c acc)
    (hbt : u.regs.PSTATE.BTYPE = 0#2) : FormRunOkAt real fullInventory u w := by
  cases i with
  | nop => exact nop_arm H hbt
  | fp => exact zeroArm H hbt _ _ entryMoves.1.1 entryMoves.1.2
  | lr => exact zeroArm H hbt _ _ entryMoves.2.1 entryMoves.2.2

private theorem seeAgree (k : Int) (r : Regs) :
    Agree rebuildLocs r (Register.SEE.set k r) :=
  agree_of_singletons fun l hl =>
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
      (seeSet_restore k r) (fun x hx => by
        rw [List.mem_singleton] at hx
        subst x
        exact see_rebuildLocs l hl)

private theorem moveAgree (d : BitVec 5) (r : Regs)
    (h : ∀ l ∈ rebuildLocs, ∀ v ∈ Forms.MoveWide.footprint (zeroMove d),
      v.overlaps l = false) : Agree rebuildLocs r (setZero d r) :=
  agree_of_singletons fun l hl =>
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
      (Forms.MoveWide.write_frames .MoveWideOp_Z (zeroMove d) r) (h l hl)

private theorem writeZero (d : BitVec 5) (r : Regs) :
    Forms.MoveWide.result .MoveWideOp_Z (zeroMove d) r = 0#64 := by
  have hk : (MoveWideOp.MoveWideOp_Z == MoveWideOp.MoveWideOp_K) = false := by decide +kernel
  have hn : (MoveWideOp.MoveWideOp_Z == MoveWideOp.MoveWideOp_N) = false := by decide +kernel
  simp [zeroMove, Forms.MoveWide.result, Forms.MoveWide.moveResult, hk, hn]
  decide +kernel

theorem Initial.runs {w : BitVec 32} (i : Initial w)
    {real : Type} [SailReal real] [SailReal.Laws real] {u x sf : State}
    {c : Cfg} {acc : AccessDescriptor} (H : S3HypFullG fullInventory fullInventory u c acc)
    (hbt : u.regs.PSTATE.BTYPE = 0#2) {draw : ArmFull.__InstrEnc × BitVec 32}
    (reach : ReachExec u sf x draw w)
    (d : DecodedForm fullInventory) (cls : classify fullInventory w = some d)
    (cs : Case d.witness.spec.Fields) (hc : cs ∈ d.witness.spec.cases) :
    ∃ t, (cs.prog real d.fields).run x = .ok () t ∧ Body x t := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  have hb : ∀ k, ∀ q : State, q.regs = Register.SEE.set k x.regs → btiFault q = false := by
    intro k q eq
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr k H reach hbt
    unfold btiFault at h ⊢
    rw [eq]; exact h
  have mv (rd : BitVec 5) (cf : classifyForm w = some Forms.MoveWide.Movz.form)
      (enc : Forms.MoveWide.Movz.data.encode (zeroMove rd) = w) :=
    regForm_case_run (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := quiet))
      rfl (real := real) H.invCanon _ Forms.MoveWide.Movz.data rfl w cf _ _ [4658]
      (setZero rd) (Forms.MoveWide.footprint (zeroMove rd)) (zeroMove rd) enc
      (btiCases_shape _ _ _ (zeroMove rd) _ _ _ (zeroProg rd) real) d cls cs hc x (hb _)
  cases i with
  | nop =>
    obtain ⟨t,hr,ht,hm⟩ := btiShape_run _ _ _ _ (nop_case (real := real) d cls cs hc) x (hb _)
    refine ⟨t, hr, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ht]
    · rfl
    · rfl
    · rfl
    · rfl
    · exact id
    · exact seeAgree _ _
  | fp =>
    obtain ⟨t,hr,ht,hm⟩ := mv _ entryMoves.1.1 entryMoves.1.2
    refine ⟨t, hr, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ht]
    · rfl
    · rfl
    · rfl
    · rfl
    · intro _
      rw [setZero, Forms.MoveWide.writeResult, writeX64_gpr _ _ _ (by decide)]
      rw [writeZero]
      simp [zeroMove]
    · exact agree_comp (seeAgree _ _) (moveAgree _ _ (by decide +kernel))
  | lr =>
    obtain ⟨t,hr,ht,hm⟩ := mv _ entryMoves.2.1 entryMoves.2.2
    refine ⟨t, hr, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ht]
    · rfl
    · rfl
    · rfl
    · rfl
    · intro h
      rw [setZero, Forms.MoveWide.writeResult, writeX64_gpr _ _ _ (by decide)]
      simpa [Vector.getElem_setIfInBounds, zeroMove] using h
    · exact agree_comp (seeAgree _ _) (moveAgree _ _ (by decide +kernel))
end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
