/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.FirstMove
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle

/-! The cycle `mov x0, x1` from any state that is ready for it. The start memory does not matter. -/

open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.Walk (Ready)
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
set_option maxHeartbeats 3500000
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

def movX : LogicalShift.Orr.Fields :=
    { sf := 1#1, shift := 0#2, Rm := 1#5, imm6 := 0#6, Rn := 31#5, Rd := 0#5 }
theorem movContinues : Continues movWord := OpStep.continues_of_ok (by decide +kernel)
theorem movNR : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord movWord = true := by decide +kernel

section
open CertiFFI.Card.Interrupt.Replay
variable {real : Type} [Sail.SailReal real] {m a : State} {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}
theorem movSite (kit : Kit Rel Stop R replayWrites @okCall) (sub : openReads decoderReads ⊆ R)
    (ref : CertiFFI.Card.Walk.Unfaulted m.regs) (act : CertiFFI.Card.Walk.Unfaulted a.regs) :
    CertiFFI.Card.Interrupt.Replay.SiteAt real Rel Stop R @okCall m a movWord := by
  register_site kit, sub, ref, act
end

theorem byteReset (s : State) (v : BitVec 64) : el0ReadByte? (seeReset s) v = el0ReadByte? s v :=
  IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset s v
theorem atFetch {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) :
    OSWitness.Deploy.NoResidual.AtFetch s := by
  obtain ⟨c,acc,_,start⟩ := r.start
  refine ⟨c,acc,?_,(IsaWitness.Release.TwoRun.ifetchAcc_seeReset s).symm.trans
    start.H.hacc,start.H.noResidual⟩
  apply (IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset s s.regs._PC).symm.trans
  cases start.H.tr with
  | mapped h _ _ => exact h.cfg
  | fault _ _ h _ _ => exact h.cfg

/-- What a state must offer before one of the two instructions. -/
structure At (P : VA → Prop) (e s : State) (k : LinuxK) (pc : BitVec 64) (w : BitVec 32) :
    Prop where
  ready : Ready s pc w
  small : Small s
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  bt : s.regs.PSTATE.BTYPE = 0#2
  el0 : MemModel.Bridge.EL0.EL0 s
  profile : MachineProfile e s
  access : EntryY.AccessOK (TagClosed P) k s

theorem movCycle {P : VA → Prop} {e s : State} {k : LinuxK} {tid : Nat}
    (h : At P e s k pcA movWord) (next : FetchAt s (pcA + 4#64) retWord)
    (facts : CoreFacts e.regs)
    (covers : ∀ j < 4, P (pcA + BitVec.ofNat 64 j)) :
    ∃ t, SailCycleV42 Rat s t ∧ At P e t k (pcA + 4#64) retWord ∧
      RegPost s t movWord 0 (orrValue s movX) (IsaWitness.Release.Export.KitL1.userNZCV (projRegs s)) := by
  have guard : RegGuard s movWord :=
    ⟨h.small, movNR, formAvoidsOkPL_append_left movContinues.av, h.bt, h.sep⟩
  obtain ⟨t, cyc, el, post⟩ :=
    orr h.ready guard movX (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have pc : t.regs._PC = pcA + 4#64 := by rw [post.out.1, h.ready.atPC]
  have half : (pcA + 4#64).getLsbD 55 = pcA.getLsbD 55 := by decide +kernel
  have ft : FetchAt t (pcA + 4#64) retWord := FetchAt.keep next h.ready post.cycle
    (formAvoidsOkPL_append_left movContinues.av) (fun j _ => (byteReset t _).trans (post.frame _))
  obtain ⟨ready, small, bt⟩ := CertiFFI.Card.Walk.Ready.advance h.ready h.small movContinues post.cycle pc half ft
  obtain ⟨c, a, f, B⟩ := h.ready.start
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B guard.av post.cycle
  let p : RunStep := ⟨0, false, .cycle, s, t⟩
  have edge : cycleEdge 0 k p .user k := ⟨rfl,rfl,rfl,rfl,rfl,cyc,h.ready.el,el⟩
  have ref : Reference P p movWord := Reference.ofReady h.ready edge (by decide +kernel) covers
  have clean : CertiFFI.Card.Interrupt.Replay.CleanSpan p p.pre.regs._PC 4 := fun j _ =>
    ((post.frame _).trans (byteReset s _)).symm
  have ev : RowEvidence P p movWord :=
    RowEvidence.ofReady ref h.ready clean h.bt (.inl movNR) (by decide +kernel)
  have site : SiteProof P p movWord := by
    intro m a _ _ _ _ g _
    exact movSite g.kit g.reads g.ref g.act
  have form := liveForm (tid := tid) (k := k) (entry := e) ev (.inl (.inl site.residue)) facts
  have cfg : EntryY.Config (TagClosed P) tid (entryControls (MachineProfile e)) k s := by
    unfold EntryY.Config
    rw [ite_eq_left h.ready.el]
    exact ⟨⟨h.el0,h.profile⟩,h.access⟩
  have out := (form cfg k s cfg (.inl rfl) ⟨rfl, fun _ _ => .inl rfl⟩ h.ready.el).2 t cyc
  unfold CertiFFI.Card.Interrupt.Outcome at out
  rw [ite_eq_left el] at out
  have cfg' := out.2
  unfold EntryY.Config at cfg'
  rw [ite_eq_left el] at cfg'
  exact ⟨t, cyc, ⟨ready, small, h2.rdd (h1.rdd h.sep), bt, cfg'.1.1, cfg'.1.2, cfg'.2⟩, post⟩
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
