/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecReady
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Straight
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.ReadReadyView (readPlan_of_view)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost eq_of_bytes plannedRead_view site_view)
open IsaWitness.Release.Export.Walk (AtExec)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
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
open IsaWitness.Std.Mem.Store
open CertiFFI.Card.Rules.Release.Export.ReadReadyView

/-- There is no page-table write for an aligned, 16-byte read in this view. -/
def CleanQ (s : State) (va : BitVec 64) : Prop :=
  ∀ i < 16, ((readAt? s (va + BitVec.ofNat 64 i) true).getD (0, none)).2 = none

theorem cleanRead {s t : State} {va : BitVec 64} {v : BitVec (16 * 8)}
    (post : PlannedReadPost s va 16 v t)
    (al : isAligned va 16 = true)
    (rd : ∀ i < 16, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome)
    (clean : CleanQ s va) : t.mem = s.mem := by
  obtain ⟨c, plan, hh, _, hm, _⟩ := post.2
  have hv := readPlan_of_view rd (fun h => by rw [al] at h; cases h)
  rw [hv] at hh
  cases hh
  rw [hm]
  unfold planUpd
  suffices aux : ∀ xs : List (Nat × Option LeafUpdate), (∀ q ∈ xs, q.2 = none) →
      xs.foldl (fun m q => applyUpdate c.ee m q.2) s.mem = s.mem by
    apply aux
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hq)
    rw [al]
    exact clean i (List.mem_range.mp hi)
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons y ys ih =>
    intro h
    rw [List.foldl_cons, h y List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

structure QView (s : State) (w : BitVec 32) (see : Int) (va : BitVec 64) (v : BitVec 128) : Prop where
  bytes : ∀ i < 16, el0ReadByte? (seeReset s) (va + BitVec.ofNat 64 i) =
    some (v.extractLsb' (8 * i) 8)
  normal : ∀ i < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s)
    (va + BitVec.ofNat 64 i)
  aligned : isAligned va 16 = true
  low : va.toNat + 16 ≤ 2 ^ 55
  clean : ∀ a, AtExec s w a → CleanQ { a with regs := Register.SEE.set see a.regs } va

theorem qRead {s a : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (h : AtExec s w a) (see : Int) (va : BitVec 64) (v : BitVec 128) (g : QView s w see va v)
    (st : State) (D : AccessDescriptor) (tc : Bool)
    (hr : st.regs = Register.SEE.set see a.regs) (hm : st.mem = a.mem) :
    ∃ t, (Call.mem (Mem.Call.read va 16
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_LOAD false tc D st.regs))).run st =
        .ok v t ∧ t.regs = st.regs ∧ t.mem = st.mem := by
  obtain ⟨c, ac, F, B⟩ := r.start
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have cl := g.clean a h
  obtain ⟨sf, draws, reach⟩ := h
  obtain ⟨rd, dis, _⟩ := site_view hCL hS4 B.H reach sep hr hm
  have ready := vectorReady hCL hS4 B.H reach sep hr hm (va := va) (n := 16)
    (by decide) (fun i hi => (g.bytes i hi).symm ▸ rfl)
    (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
      hCL hS4 B.H reach hr hm (g.normal i hi)) g.low g.aligned tc D
  obtain ⟨d, t, run, post⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run ready
  have hb : ∀ i < 16, (el0ReadByte? st (va + BitVec.ofNat 64 i)).isSome :=
    fun i hi => by rw [rd, g.bytes i hi]; rfl
  have hv := plannedRead_view post dis hb (fun h => by rw [g.aligned] at h; cases h)
  have hd : d = v := eq_of_bytes fun i hi => Option.some.inj
    ((hv i hi).symm.trans ((rd _).trans (g.bytes i hi)))
  subst d
  rw [hr]
  refine ⟨t, run, post.1.trans hr, cleanRead post g.aligned hb ?_⟩
  intro i hi
  have he := IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
    { a with regs := Register.SEE.set see a.regs } st (va + BitVec.ofNat 64 i) hr
  specialize cl i hi
  unfold readAt? at cl ⊢
  rw [he]
  unfold memOf
  rw [hm]
  exact cl
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
