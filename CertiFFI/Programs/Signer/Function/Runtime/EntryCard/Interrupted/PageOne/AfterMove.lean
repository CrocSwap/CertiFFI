/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.EntryConditions
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.DebugStatus
public import CertiFFI.Card.Walk.WordResult

/-! What holds after `mov x0, x1` from the start state. -/

open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left)
@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)

open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Chip
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)

open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join (kernel record)
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open IsaWitness.Std.Regime IsaWitness.Release.Export.Assumptions

theorem sB_quiet : NoUpdate sB pcA :=
  same.noUpdate (fun c pa u hc o => s0_quiet _ _ c pa u hc o)

theorem movValue (s : State) : orrValue s movX = s.regs.gpr[1] := by
  have vec : IsaWitness.Release.Export.KitL1.gprVec (projRegs s) = s.regs.gpr := by simp [IsaWitness.Release.Export.KitL1.gprVec, projRegs]
  unfold orrValue
  rw [vec]
  generalize s.regs.gpr = g
  change (IsaWitness.Release.Export.KitL1.rd64G 31#5 g ||| (IsaWitness.Release.Export.KitL1.rd64G 1#5 g <<< (0 : Nat))) = g[1]
  rw [BitVec.shiftLeft_zero, CertiFFI.Card.Walk.WordResult.read64 g 1#5 (by decide)]
  have z : IsaWitness.Release.Export.KitL1.rd64G 31#5 g = 0#64 := by simp [IsaWitness.Release.Export.KitL1.rd64G]
  rw [z, BitVec.zero_or]; rfl

theorem viewsEq {s t : State} (m : t.mem = s.mem) (c : ∀ v, cfgAt t v = cfgAt s v) (v : VA) :
    userMap t v = userMap s v ∧ userMem t v = userMem s v := by
  have mm : memOf t = memOf s := by unfold memOf; rw [m]
  constructor
  · simp only [userMap, readTranslation, fetchTranslation, UserTranslation.readTranslation,
      UserTranslation.fetchTranslation, el0ReadPA?, el0FetchPA?, el0Write?, c, mm]
  · simp only [userMem, el0ReadByte?, c, mm, m]

/-- After the first instruction. `P` is the signer's footprint, `kernel` the witness kernel. -/
structure After (t : State) : Prop where
  at1 : At (SignerFootprint record) sB t kernel (pcA + 4#64) retWord
  mem : t.mem = sB.mem
  cfg : ∀ v, cfgAt t v = cfgAt sB v
  irqOpen : t.regs.PSTATE.I = 0#1
  pc : t.regs._PC = pcA + 4#64
  gpr : t.regs.gpr = sB.regs.gpr.setIfInBounds 0 (sB.regs.gpr[1])
  map : userMap t = userMap sB
  bytes : userMem t = userMem sB
  start : OSWitness.Deploy.NoResidual.AtFetch t
  debug : t.regs.bank_BitVec_64 .MDCCSR_EL0 = 0#64

theorem afterMov : (∃ t, SailCycleV42 Rat sB t) ∧ ∀ t, SailCycleV42 Rat sB t → After t := by
  obtain ⟨s1, cyc, next, post⟩ := movCycle (tid :=
    0) startAt sB_ret startFacts (fun j hj => covers j (by omega))
  refine ⟨⟨s1, cyc⟩, fun t ht => ?_⟩
  have e : s1 = t := by
    unfold SailCycleV42 at cyc ht
    rw [cyc] at ht
    cases ht; rfl
  subst e
  have av := formAvoidsOkPL_append_left movContinues.av
  have cfg := cycleCfg startAt.ready av post.cycle
  have mem : s1.mem = sB.mem := by
    obtain ⟨x, ⟨f, d, reach⟩, m⟩ := post.out.2.2.2.2.2.2
    exact m.trans (reachMem startAt.ready sB_quiet reach)
  have dbg : s1.regs.bank_BitVec_64 .MDCCSR_EL0 = 0#64 := by
    obtain ⟨c, a, f, B⟩ := startAt.ready.start
    have ag := IsaWitness.Release.Export.S3Rebuild.next_agree B av post.cycle
    have h := congrArg (fun r : Regs => r.bank_BitVec_64 .MDCCSR_EL0) (ag (.bBitVec_64 .MDCCSR_EL0)
      (by decide +kernel))
    rw [sB_reset] at h
    have z : sB.regs.bank_BitVec_64 .MDCCSR_EL0 = 0#64 := by rw [sB_regs]; exact mdccsr
    have k : (seeReset s1).regs.bank_BitVec_64 .MDCCSR_EL0 = sB.regs.bank_BitVec_64 .MDCCSR_EL0 :=
      by
      simpa [Loc.copy] using h.symm
    exact k.trans z
  exact { at1 := next, mem := mem, cfg := cfg, pc := next.ready.atPC, start := atFetch next.ready
          debug := dbg
          irqOpen := (keepsI startAt.ready movAvoidsI post.cycle).trans
            (by rw [sB_regs]; exact spsrI)
          gpr := by rw [← movValue]; exact post.out.2.1
          map := funext fun v => (viewsEq mem cfg v).1
          bytes := funext fun v => (viewsEq mem cfg v).2 }
/-- The value the function returns. -/
theorem result42 {t : State} (h : After t) : t.regs.gpr[0] = 42#64 ∧ t.regs.gpr[30] = entry := by
  have one : sB.regs.gpr[1] = 42#64 := by
    have g : sB.regs.gpr = Vector.ofFn pairX := by rw [sB_regs]; exact s0_gpr
    have h1 : (Vector.ofFn pairX)[1] = pairX ⟨1, by decide⟩ := Vector.getElem_ofFn _
    simp only [g]; exact h1
  have link : sB.regs.gpr[30] = entry := by
    have h := s0_x30
    simp only [sB_regs]; exact h
  simp only [h.gpr]
  constructor
  · rw [Vector.getElem_setIfInBounds_self]; exact one
  · rw [Vector.getElem_setIfInBounds_ne _ (by decide)]; exact link
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
