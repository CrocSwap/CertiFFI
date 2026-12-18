/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Tests.State.CardW11
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
/-!
# `Release.Export.D2049.SvebKit26`: D2049 witness for `CardRegArm.regArm` (D2189 P1)

W11's own register-form arm: the `regArm` call of `CardW11.userCycle_w11`, at `W11.st` with the
fetched `ADD X0, X0, #0` (0x91000000, `AddSubImm.Add`, `addX`), the export instance `I0`
(`Forms.Export.instance` at `CensusEncQV2` / `FormInventory.quiet`), `inv = fullInventory`, the
`bti`-case shape (`SvebM1b.btiCases_shape`), `site_bti` for the BTI check and the
`start_of_entry_W11` bundle's `S3HypFullG`.
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit26
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.CardW11
open CertiFFI.Card.Tests.State.W11
open Sail ArmFull ArmFull.Functions
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance]
  CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance]
  CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts

/-- D2049 joint witness of `CardRegArm.regArm`: W11's ADD arm. -/
theorem w_regArm :
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance @Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid @Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
      IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
      IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
      IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧
      IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
      IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧
      ∃ (real : Type) (_ : SailReal real) (inv : InventoryWitnesses),
        (∀ (f : Form) (W : FormWitness f), inv f = some W →
          IsaWitness.Forms.Export.Inventory.canon I hI f = some W) ∧
        ∃ (f : Form) (D : FormData f), IsaWitness.Forms.Export.Inventory.fullData f = some D ∧
        ∃ (u : State) (w : BitVec 32), classifyForm w = some f ∧
        ∃ (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint) (x : D.Fields),
          D.encode x = w ∧
          (∀ c ∈ D.cases, CertiFFI.Card.Rules.Release.Export.SvebM1b.RegShape see ks sites Wr fp
            (c.prog real x)) ∧
          (∀ r, (Wr r).PSTATE.EL = r.PSTATE.EL) ∧
          (∀ sF sX drawn, ReachExec u sF sX drawn w →
            ∀ s' : State, s'.regs = Register.SEE.set see sX.regs →
              IsaWitness.Std.btiFault s' = false) ∧
          IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
          ∃ (canon : InventoryWitnesses) (c0 : Translate.Cfg) (acc : AccessDescriptor),
            S3HypFullG canon inv u c0 acc := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, sF, B⟩ := start_of_entry_W11 Rat
  have hst := CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st
  have H := B.H
  rw [hst] at H
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hbt : st.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
  exact ⟨_, _, IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
      (V := IsaWitness.Release.Export.FormInventory.quiet), rfl,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Rat, inferInstance, _, fun _ _ h => h, _,
    IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data, rfl, st, 0x91000000#32, by decide +kernel,
    _, _, [3921, 3922, 3923], IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false addX,
    IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false addX, addX, encode_addX,
    CertiFFI.Card.Rules.Release.Export.SvebM1b.btiCases_shape _ _ _ addX _ _ _ (CertiFFI.Card.Rules.Release.Export.KitL1.addSubImm_prog false false addX) Rat,
    addImm_el addX,
    fun _ _ _ reach s' hs' => by
      have h := CertiFFI.Card.Rules.Release.Export.SvebM1b.site_bti hS4
        IsaWitness.Forms.Impl.Forms.AddSubImm.Add.form.seeIndex H reach hbt
      unfold IsaWitness.Std.btiFault at h ⊢; rw [hs']; exact h,
    hS4, _, c, acc, H⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit26
