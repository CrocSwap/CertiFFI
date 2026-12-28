/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Run
open IsaWitness.Release.Export.KitMem (OwnWritesView)
open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_refl extraKept_trans formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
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

open S3Rebuild CycleKeepsUser KitMem
open OSWitness.Contract
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)

namespace Table
variable {a : Table} {s₀ s t u : State} {i j : Nat}

/-- A single instruction supplies its cycle and register frame. The caller
uses the more precise outputs (address, data, flags) to prove the next row. -/
structure Effect (a : Table) (s t : State) : Prop where
  cycle : UserCycle Rat fullInventory s t
  extra : ExtraKept s.regs t.regs
  vec : ∀ n : Fin 32, (t.regs._Z[n]).extractLsb' 0 128 = (s.regs._Z[n]).extractLsb' 0 128
  frame : OwnWritesView s t (TagClosed a.writes)

theorem At.ofFrame (cur : a.At s₀ i s) (good : a.Valid) (hi : i < a.len)
    (e : a.Effect s t) (walk : Walks (seeReset s) (seeReset t))
    (agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs) : a.Run 1 s t := by
  refine ⟨?_,walk,agree,e.extra,e.vec,e.frame⟩
  intro main k
  let st : RunStep := ⟨main,false,.cycle,s,t⟩
  have action : cycleEdge main k st .user k :=
    ⟨rfl,rfl,rfl,rfl,rfl,e.cycle.1,cur.cur.ready.el,e.cycle.2.2.2⟩
  refine ⟨[st],[k,k],[.user],.cons rfl action (.nil _ _),rfl,?_⟩
  intro x hx
  cases List.mem_singleton.mp hx
  exact ⟨fun hit => good.miss i hi (cur.pc.symm.trans hit),
    cur.pc.symm ▸ good.region i hi,e.frame,i,hi,cur.toRow,cur.cur,
    .refl _,IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _,extraKept_refl _⟩

theorem At.one (cur : a.At s₀ i s) (good : a.Valid) (hi : i < a.len)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid (a.word i))
    (e : a.Effect s t) : a.Run 1 s t := by
  obtain ⟨_,_,_,B⟩ := cur.cur.ready.start
  obtain ⟨_,h₁,h₂⟩ := Step.cycle_hops B av e.cycle
  exact cur.ofFrame good hi e (.snoc (.snoc (.refl _) h₁) h₂) (next_agree B av e.cycle)

theorem At.advance (cur : a.At s₀ i s) (good : a.Valid) (hi : i+1 < a.len)
    (static : Continues (a.word i)) (e : a.Effect s t) (row : a.Row (i+1) t) :
    a.Run 1 s t ∧ a.At s₀ (i+1) t := by
  have h : i < a.len := by omega
  have run := cur.one good h (formAvoidsOkPL_append_left static.av) e
  refine ⟨run,row,?_,cur.walk.trans run.walk,agree_comp cur.agree run.agree,
    extraKept_trans cur.extra run.extra⟩
  refine (cur.cur.advance static e.cycle row.pc ((good.half hi).trans (good.half h).symm)
    (site hi) ?_).1
  intro p w hc j hj
  obtain ⟨l,m⟩ := good.safe p w hc j hj
  rw [el0ReadByte_seeReset]
  exact e.frame _ l m

/-- Evidence for a stretch ending before the terminal cut. The source is
universally quantified, so composition cannot select a favorable state. -/
def Block (a : Table) (s₀ : State) (i n : Nat) : Prop :=
  ∀ s, a.At s₀ i s → ∃ t, a.Run n s t ∧ a.At s₀ (i+n) t

theorem Block.append {n : Nat} (p : a.Block s₀ i j) (q : a.Block s₀ (i+j) n) :
    a.Block s₀ i (j+n) := by
  intro s h
  obtain ⟨v,x,hv⟩ := p s h
  obtain ⟨t,y,ht⟩ := q v hv
  exact ⟨t,x.append y,by rw [← Nat.add_assoc]; exact ht⟩

end Table
end CertiFFI.Card.Walk
end
