/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.LoadImm
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Point
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.KitL1 (rd64G)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left site_bti)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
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
open KitL1
variable {L : Layout} {o s t : State} {p q : Point} {m : Bytes}

open KitMem IsaWitness.Release.Export.KitLdpPost Forms.LoadStore IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Release.Export

theorem Visit.base (h : Visit L o p m s) (n : BitVec 5) :
    baseVal n s.regs = if n.toNat = 31 then p.sp else rd64G n p.gpr := by
  unfold baseVal
  rw [h.sp, IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, h.gpr]
  rfl

def Writable (L : Layout) (a : BitVec 64) (n : Nat) : Prop :=
  (List.range n).all (fun i => L.writable (a + BitVec.ofNat 64 i)) = true

def Reads (L : Layout) (m : Bytes) (a : BitVec 64) (n : Nat) (d : BitVec (n*8)) : Prop :=
  (List.range n).all (fun j => L.mapped (a + BitVec.ofNat 64 j) &&
    m (a + BitVec.ofNat 64 j) == d.extractLsb' (8*j) 8) = true

theorem Visit.write (h : Visit L o p m s) {a : BitVec 64} {n : Nat}
    (ok : Writable L a n) : ∀ i < n, (el0Write? (seeReset s) (a + BitVec.ofNat 64 i)).isSome :=
  fun i hi => h.track.pages.write _ (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

theorem Visit.normal (h : Visit L o p m s) {a : BitVec 64} {n : Nat} {d : BitVec (n*8)}
    (ok : Reads L m a n d) :
    ∀ i < n, ReadReadyView.NormalLeaf (seeReset s) (a + BitVec.ofNat 64 i) :=
  fun i hi => h.track.pages.normal _ ((Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp ok i (List.mem_range.mpr hi))).1

theorem Visit.loadView (h : Visit L o p m s) (e : Ordinary L p q)
    {see : Int} {dsz : Nat} {rn : BitVec 5} {off a : BitVec 64}
    {d : BitVec (dbytes dsz * 8)}
    (addr : baseVal rn s.regs + off = a)
    (sp : rn.toNat = 31 → (p.sp != Align_bits p.sp 16) = false)
    (sz : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (read : Reads L m a (dbytes dsz) d)
    (low : a.toNat + dbytes dsz ≤ 2 ^ 55)
    (al : Mem.Store.isAligned a (dbytes dsz) = true) :
    LoadView s p.word see dsz rn off d := by
  refine ⟨e.nr, formAvoidsOkPL_append_left e.cont.av, ?_, h.track.sep,
    by rw [h.sp]; exact sp, sz, by rw [addr]; exact h.content.view read,
    by rw [addr]; exact h.normal read, by rw [addr]; exact low, by rw [addr]; exact al⟩
  rintro u ⟨f,draw,reach⟩
  obtain ⟨_,_,_,B⟩ := h.track.ready.start
  exact site_bti IsaWitness.Export.S4.s4_fetchInstr see B.H reach (h.bt e.clear)

theorem Visit.load (h : Visit L o p m s) (e : Ordinary L p q)
    {rt : BitVec 5} {v : BitVec 64} (r : LoadPost s t rt v)
    (pc : p.pc + 4#64 = q.pc) (g : p.gpr.setIfInBounds rt.toNat v = q.gpr)
    (sp : p.sp = q.sp) (fl : q.flags = p.flags ∨ q.flags = none)
    (v0 : q.q0 = p.q0) (v1 : q.q1 = p.q1) : Visit L o q m t := by
  refine h.advance e r.cycle (by rw [r.pc,h.track.ready.atPC,pc])
    (by rw [r.gpr,h.gpr,g]) (r.kept.1.1.trans (h.sp.trans sp)) ?_
    (h.vector v0 v1 r.kept.1.2.2.2.2.2.2) r.kept.2 (.same r.frame) (h.content.same r.frame)
  rcases fl with fl | fl
  · exact h.preserveFlags fl r.flags
  · simp [fl]
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
