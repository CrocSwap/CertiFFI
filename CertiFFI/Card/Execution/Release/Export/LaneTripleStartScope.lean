/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LaneTripleStartScope
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5DStart
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5DCycle
import IsaWitness.ModelIface.Step.Export.UserZScope
public import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

/-! # User Lane L5D (`#373` `LaneTripleStart`): `tripleStart` preserves 357S premises & `CfgScope` -/

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Assumptions.L1CycleStartPremises357S (chip osMaintained runState word)
open IsaWitness.Release.Export.Assumptions.WordPremises (classified esbCfg invCanon ls64Out noImpDefSys noLdxpDefect witnessed)
open IsaWitness.Release.Export.Assumptions.WordPremises357S (word357)
open IsaWitness.Release.Export.LaneTripleStartScope (tripleStart_cfgScope)
open IsaWitness.Release.Export.Assumptions.ChipPremises (aa64el0 census el3SysTrapRes0 gcsEnRes0 implementationParameters intCfg ls64Dep mte4PAuth2 noAArch32Above noMteStoreOnly nonSecure securityEncoding)
open IsaWitness.Release.Export.Assumptions.RunPremises (aarch64 el0 hacc hnoIllegal hnoReset noResidual noTx seeClean tr)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.User.Lanes OSWitness.Deploy.Execution.Proof.Lanes IsaWitness.Cycle.Proof.User.Structure CertiFFI.Card.Execution.Proof.Structure
open IsaWitness.ModelIface.Step.Export.UserZScope
open IsaWitness.Std.Kit.Closure.WKeep (W)

namespace CertiFFI.Card.Execution.Release.Export.LaneTripleStartScope
set_option autoImplicit false
set_option maxHeartbeats 800000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

private def tripleZ (base : State) (v0 v1 : BitVec 128) : Vector (BitVec 2048) 32 :=
  (base.regs._Z.set 0 (BitVec.zeroExtend 2048 v0)).set 1 (BitVec.zeroExtend 2048 v1)

private theorem tripleStart_eq_W (base : State) (v0 v1 : BitVec 128) :
    tripleStart base v0 v1 = W Register._Z (tripleZ base v0 v1) base := rfl

private theorem agree_control_Z (s : State) (z : Vector (BitVec 2048) 32) :
    Agree ArchFacts.translationControlLocs s.regs (W Register._Z z s).regs := by
  intro l hl
  have hz : ∀ i : Fin 32, Loc.z i ∉ ArchFacts.translationControlLocs := by decide
  have hv : ∀ i : Fin 32, Loc.vlow i ∉ ArchFacts.translationControlLocs := by decide
  have hne : ∀ i, l ≠ .z i ∧ l ≠ .vlow i := fun i =>
    ⟨fun eq => hz i (eq ▸ hl), fun eq => hv i (eq ▸ hl)⟩
  have hcopy : ∀ (l : Loc), (∀ i, l ≠ .z i ∧ l ≠ .vlow i) →
      l.copy s.regs (W Register._Z z s).regs = (W Register._Z z s).regs := by
    intro l' h'
    have eq := LocAlg.copy_self l' (W Register._Z z s).regs
    cases l' with
    | z i => exact ((h' i).1 rfl).elim
    | vlow i => exact ((h' i).2 rfl).elim
    | field f => cases f <;> exact eq
    | _ => exact eq
  exact hcopy l hne

private theorem cfgAt_Z (s : State) (z : Vector (BitVec 2048) 32) (va : BitVec 64) :
    cfgAt (W Register._Z z s) va = cfgAt s va :=
  IsaWitness.Export.C2.cfgAtControlLocal s (W Register._Z z s) va (agree_control_Z s z)

private theorem dataBacked_Z {s : State} (z : Vector (BitVec 2048) 32)
    (h : DataMemoryBacked s) : DataMemoryBacked (W Register._Z z s) where
  cfg := fun va => by rw [cfgAt_Z]; exact h.cfg va
  walkBacked := fun va c hc => by rw [cfgAt_Z] at hc; exact h.walkBacked va c hc
  pageBacked := fun va c hc => by rw [cfgAt_Z] at hc; exact h.pageBacked va c hc
  tablesProtected := fun va c hc a hf hw alt ha pa at' nG gp ho va' c' hc' => by
    rw [cfgAt_Z] at hc hc'
    exact h.tablesProtected va c hc a hf hw alt ha pa at' nG gp ho va' c' hc'
  littleEndian := fun k => by rw [bigEndian_Z]; exact h.littleEndian k

private theorem memPremises_Z {s : State} (z : Vector (BitVec 2048) 32)
    (h : Mem.Store.MemPremises s) : Mem.Store.MemPremises (W Register._Z z s) where
  lse2 := h.lse2
  noMTE2 := h.noMTE2
  noAlignCheck := (alignmentEnforced_Z s z).trans h.noAlignCheck

private theorem fetchOutcome_Z {s : State} {pc : BitVec 64} {c : Cfg} {acc : AccessDescriptor}
    (z : Vector (BitVec 2048) 32) (h : FetchTranslationOutcome s pc c acc) :
    FetchTranslationOutcome (W Register._Z z s) pc c acc := by
  cases h with
  | mapped scope mem ok =>
    exact .mapped (inScope_Z z (cfgAt_Z s z pc) scope) (memPremises_Z z mem) ok
  | fault k l scope mem flt =>
    exact .fault k l (inScope_Z z (cfgAt_Z s z pc) scope) (memPremises_Z z mem) flt

private theorem atom_holds_Z (a : Atom) (s : State) (z : Vector (BitVec 2048) 32) :
    a.holds (W Register._Z z s).regs = a.holds s.regs := by
  cases a <;> rfl

/-- `tripleStart base v0 v1` preserves `L1CycleStartPremises357S` for all `(v0, v1)`. -/
theorem tripleStart_premises357S {canon inv : InventoryWitnesses} {base : State}
    {c : Cfg} {acc : AccessDescriptor}
    (h : L1CycleStartPremises357S canon inv base c acc) (v0 v1 : BitVec 128) :
    L1CycleStartPremises357S canon inv (tripleStart base v0 v1) c acc := by
  rw [tripleStart_eq_W]
  let z := tripleZ base v0 v1
  exact {
    chip := {
      aa64el0 := h.chip.aa64el0
      noAArch32Above := h.chip.noAArch32Above
      implementationParameters := h.chip.implementationParameters
      securityEncoding := h.chip.securityEncoding
      census := ⟨h.chip.census.1, h.chip.census.2, h.chip.census.3, h.chip.census.4,
        h.chip.census.5, h.chip.census.6,
        ⟨h.chip.census.7.1, h.chip.census.7.2, h.chip.census.7.3, h.chip.census.7.4⟩⟩
      intCfg := h.chip.intCfg
      nonSecure := h.chip.nonSecure
      gcsEnRes0 := h.chip.gcsEnRes0
      ls64Dep := h.chip.ls64Dep
      noMteStoreOnly := h.chip.noMteStoreOnly
      mte4PAuth2 := h.chip.mte4PAuth2
      el3SysTrapRes0 := h.chip.el3SysTrapRes0
    }
    osMaintained := {
      software := {
        atoms := fun a ha => by rw [atom_holds_Z]; exact h.osMaintained.software.atoms a ha
        edscrNonDebug := h.osMaintained.software.edscrNonDebug
        mair := h.osMaintained.software.mair
        e0pd1 := h.osMaintained.software.e0pd1
      }
      debugOff := debugOff_Z z h.osMaintained.debugOff
      catchQuiet := h.osMaintained.catchQuiet
      cycleReady := ⟨h.osMaintained.cycleReady.1, h.osMaintained.cycleReady.2⟩
      syncCfg := h.osMaintained.syncCfg
      memCfg := memPremises_Z z h.osMaintained.memCfg
      pmuUserOff := h.osMaintained.pmuUserOff
      noStep := h.osMaintained.noStep
      dataBacked := dataBacked_Z z h.osMaintained.dataBacked
    }
    word := {
      witnessed := h.word.witnessed
      classified := h.word.classified
      noLdxpDefect := h.word.noLdxpDefect
      noImpDefSys := h.word.noImpDefSys
      esbCfg := h.word.esbCfg
      ls64Out := h.word.ls64Out
      invCanon := h.word.invCanon
      word357 := h.word.word357
    }
    runState := {
      el0 := h.runState.el0
      aarch64 := h.runState.aarch64
      seeClean := h.runState.seeClean
      noTx := h.runState.noTx
      hacc := (ifetchAcc_Z base z).trans h.runState.hacc
      tr := fetchOutcome_Z z h.runState.tr
      noResidual := h.runState.noResidual
      hnoReset := h.runState.hnoReset
      hnoIllegal := h.runState.hnoIllegal
    }
  }

/-- **D1235 `LaneTripleStart` (Row 373)**: varying low `V0, V1` over `BitVec 128 × BitVec 128`
preserves `L1CycleStartPremises357S`, `CfgScope`, and `LaneAgree [0, 1]` for every `(v0, v1)`,
with injectivity into `UserRegs`. -/
theorem laneTripleStart_complete {canon inv : InventoryWitnesses} {base : State}
    {c : Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S canon inv base c acc) (cfg : CfgScope base) :
    (∀ v0 v1 : BitVec 128,
      L1CycleStartPremises357S canon inv (tripleStart base v0 v1) c acc ∧
      CfgScope (tripleStart base v0 v1) ∧
      LaneAgree [0, 1] (projRegs base) (projRegs (tripleStart base v0 v1))) ∧
    Function.Injective (fun p : BitVec 128 × BitVec 128 =>
      projRegs (tripleStart base p.1 p.2)) :=
  ⟨fun v0 v1 => ⟨tripleStart_premises357S start v0 v1, tripleStart_cfgScope cfg v0 v1,
    tripleStart_laneAgree base v0 v1⟩, tripleStart_projRegs_inj base⟩

end CertiFFI.Card.Execution.Release.Export.LaneTripleStartScope
end
