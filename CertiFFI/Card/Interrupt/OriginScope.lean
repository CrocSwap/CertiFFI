/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.OriginStart
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Export
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.WalkDisjoint
public import IsaWitness.ModelIface.Arch.Export.ArchFacts

/-! Translation scope at the intermediate states of a traced instruction. The state has the start
state's control registers and a memory the instruction's own writes produced. Register fields come
from the register agreement, the stage-1 enable from `SCTLR_EL2`, and the descriptor bytes from
the start state's backing, since the walks read the same descriptors and no byte is removed. The
two model queries, the current security state and debug quiet, are inputs at the intermediate
state. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export
open ArmFull ArmFull.Functions
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000

/-- The debug-quiet conjunct of `OriginInScope`. -/
def DebugQuietAt (t : State) : Prop :=
  (∃ g, runVal (AArch64_GenerateDebugExceptions ()) t = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get t.regs) = 0#1)) ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) t = some false

/-- What the start state supplies. -/
structure ScopeStart (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noA32 : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  idle : Register.SPESampleInFlight.get s.regs = false
  mmu : _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) = 1#1
  backed : DataMemoryBacked s

variable {s u : State} {m : Mem} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}

/-- Every descriptor a walk reads at the intermediate memory is present and off the device
pages. -/
theorem originDescriptors (backed : DataMemoryBacked s) (taken : Origins.TakenMem s m)
    (cfg : cfgAt s va = some c) (ac : IsaWitness.Std.Translate.Access) :
    ∀ a ∈ (translate c (memOf {u with mem := m}) ac va).reads, ∀ i < 8,
      (m.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧
        (a + i) >>> 16 ≠ UART_BASE.toNat := by
  intro a ha i hi
  have data := IsaWitness.Cycle.Proof.User.Translation.reads_subset_data c _ ac va ha
  have same := takenInv_reads_eq taken cfg
  have at_s : a ∈ (translate c (memOf s) ⟨false, true, false, true⟩ va).reads := same ▸ data
  obtain ⟨present, regular⟩ := backed.walkBacked va c cfg ⟨false, true, false, true⟩ rfl a at_s i hi
  refine ⟨taken.2.2.2 (a + i) present, ?_⟩
  unfold isMMIO at regular
  simpa using regular

/-- Translation scope at an intermediate state. -/
theorem originScope (start : ScopeStart s) (regime : c.regime = .Regime_EL20)
    (regs : OriginRegsEq s.regs u.regs) (taken : Origins.TakenMem s m)
    (cfgSame : ∀ va, cfgAt u va = cfgAt s va) (cfg : cfgAt s va = some c)
    (el : acc.el = EL0) (ss : acc.ss = SecurityState.SS_NonSecure)
    (kind : OriginTranslateKind acc.acctype)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (security : runVal (CurrentSecurityState ()) {u with mem := m} = some .SS_NonSecure)
    (quiet : DebugQuietAt {u with mem := m}) :
    OriginInScope {u with mem := m} va acc c := by
  have feat : ∀ f, featureAt u.regs f = featureAt s.regs f := fun f => by
    simp only [featureAt, regs.feat]
  refine {
    cfg := ?_
    el0 := el
    nonsecure := ss
    kind := kind
    plain := plain
    s1on := ?_
    execEL0 := regs.el.symm.trans start.el0
    aarch64 := regs.nrw.symm.trans start.aarch64
    aa64el0 := (feat _).trans start.aa64el0
    noA32 := ⟨(feat _).trans start.noA32.1, (feat _).trans start.noA32.2.1,
      (feat _).trans start.noA32.2.2⟩
    curSS := ss ▸ security
    noSPE := (regs.bBool .SPESampleInFlight rfl).symm.trans start.idle
    debugQuiet := quiet
    descMem := originDescriptors start.backed taken cfg _ }
  · exact (IsaWitness.Std.Translate.Proof.cfgAt_regs_only u {u with mem := m} va rfl).trans
      ((cfgSame va).trans cfg)
  · rw [regime]
    have e : Register.SCTLR_EL2.get u.regs = Register.SCTLR_EL2.get s.regs :=
      (regs.b64 .SCTLR_EL2 rfl).symm
    show some (_get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get u.regs) == 1#1) = some true
    rw [e, start.mmu]
    rfl

end CertiFFI.Card.Interrupt
end
