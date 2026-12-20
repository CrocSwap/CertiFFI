/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Segment
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Platform
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Progress
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Cursor
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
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
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.arch_S3ProfileOff
attribute [local instance] SveV1Closed.arch_S3Interrupt
attribute [local instance] SveV1Closed.step_S3SyncEnd
attribute [local instance] SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open S3Rebuild S3RebuildCfg.CfgCarry CycleKeepsUser CycleKeepsUserOk
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release IsaWitness.Release.Export IsaWitness.Std.Regime
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3RebuildMem
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)

open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open KitMem

/-- A caller-owned stretch with a fixed write allowance. Each stretch
retains both its raw steps and the machine facts for the next cut. -/
structure Chunk (main : Nat) (k : LinuxK) (ret : VA) (W : VA → Prop)
    (n : Nat) (s t : State) : Prop where
  steps : ∃ xs, Segment main k ret (fun _ => W) n s t xs
  walk : KeepsWalk s t
  agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs
  extra : ExtraKept s.regs t.regs
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  frame : OwnWritesView s t (TagClosed W)

namespace Chunk
variable {main i j : Nat} {k : LinuxK} {s t u : State} {ret : VA} {W : VA → Prop}

theorem append (a : Chunk main k ret W i s t) (b : Chunk main k ret W j t u) :
    Chunk main k ret W (i+j) s u := by
  obtain ⟨_,p⟩ := a.steps
  obtain ⟨_,q⟩ := b.steps
  exact ⟨⟨_,p.append q⟩, fun P h hs => b.walk P h (a.walk P h hs),
    agree_comp a.agree b.agree, extraKept_trans a.extra b.extra,
    fun n => (b.vec n).trans (a.vec n),
    fun x lo out => (b.frame x lo out).trans (a.frame x lo out)⟩

theorem one {pc : VA} {w : BitVec 32} (r : Ready s pc w)
    (miss : pc ≠ ret) (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w)
    (cyc : UserCycle Rat fullInventory s t)
    (extra : ExtraKept s.regs t.regs)
    (vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (frame : OwnWritesView s t (TagClosed W)) : Chunk main k ret W 1 s t := by
  let st : RunStep := ⟨main,false,.cycle,s,t⟩
  have edge : EntryCard.user main k st .user k :=
    ⟨rfl,rfl,rfl,rfl,rfl,cyc.1,r.el,cyc.2.2.2⟩
  obtain ⟨_,_,_,B⟩ := r.start
  obtain ⟨_,h1,h2⟩ := Step.cycle_hops B av cyc
  refine ⟨⟨[st],⟨_,_,.cons rfl edge (.nil _ _)⟩,Nat.le_refl _,?_,?_⟩,
    fun _ h hs => h (h hs h1) h2, next_agree B av cyc, extra,vec,frame⟩
  · intro x hx retx
    cases List.mem_singleton.mp hx
    exact miss (r.atPC.symm.trans retx.2)
  · intro left x right split v lo diff
    have mem : x ∈ [st] := by rw [split]; simp
    cases List.mem_singleton.mp mem
    exact Classical.byContradiction fun out => diff (frame v lo out).symm

theorem advance {code : Text} {pc p : VA} {w v : BitVec 32}
    (cur : Cursor code s pc w) (miss : pc ≠ ret) (hw : Continues w)
    (cyc : UserCycle Rat fullInventory s t)
    (extra : ExtraKept s.regs t.regs)
    (vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (hp : t.regs._PC = p) (half : p.getLsbD 55 = pc.getLsbD 55) (site : code p v)
    (safe : ∀ q b, code q b → ∀ i < 4, let x := q + BitVec.ofNat 64 i
      x.getLsbD 55 = false ∧ ¬ TagClosed W x)
    (frame : OwnWritesView s t (TagClosed W)) :
    Chunk main k ret W 1 s t ∧ Cursor code t p v := by
  refine ⟨one cur.ready miss (formAvoidsOkPL_append_left hw.av) cyc extra vec frame, (cur.advance hw cyc hp half site ?_).1⟩
  intro q b hb i hi
  obtain ⟨lo,out⟩ := safe q b hb i hi
  rw [el0ReadByte_seeReset]
  exact frame _ lo out

end Chunk
end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
