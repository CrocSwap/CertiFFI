/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.WritePair
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.JoinMem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.SvebM1b (ExtraKept formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.KitMem (InFoot)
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

theorem Visit.writeGuard (h : Visit L o p m s) (e : Ordinary L p q)
    {rn : BitVec 5} {a va : BitVec 64} {n : Nat} (addr : va = a)
    (sp : rn.toNat = 31 → (p.sp != Align_bits p.sp 16) = false)
    (wr : Writable L a n) (al : Mem.Store.isAligned a n = true)
    (sz : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (low : a.toNat + n ≤ 2 ^ 55) :
    WriteGuard s p.word rn va n := by
  rw [addr]
  exact ⟨e.nr,formAvoidsOkPL_append_left e.cont.av,h.bt e.clear,h.track.small,h.track.sep,
    h.track.pages.alias a n,by rw [h.sp]; exact sp,h.write wr,al,sz,low⟩

theorem Visit.store (h : Visit L o p m s) (e : Ordinary L p q)
    {a : BitVec 64} {n : Nat} {d : BitVec (n*8)} (r : WritePost s t a n d)
    (lo : 0x20000000 ≤ a.toNat) (hi : a.toNat + n ≤ 2^55)
    (pc : p.pc + 4#64 = q.pc) (g : p.gpr = q.gpr) (sp : p.sp = q.sp)
    (fl : q.flags = p.flags ∨ q.flags = none) (v0 : q.q0 = p.q0) (v1 : q.q1 = p.q1) :
    Visit L o q (patch m a n d) t := by
  obtain ⟨⟨sp',_,N,Z,C,V,vec⟩,extra⟩ := r.kept
  refine h.advance e r.cycle (by rw [r.pc,h.track.ready.atPC,pc])
    (r.gpr.trans (h.gpr.trans g)) (sp'.trans (h.sp.trans sp)) ?_
    (h.vector v0 v1 vec) extra (.store lo hi r.frame) (h.content.store a n d hi r.frame r.bytes)
  rcases fl with fl | fl
  · exact h.preserveFlags fl ⟨N,Z,C,V⟩
  · simp [fl]

theorem Visit.storePair (h : Visit L o p m s) (e : Ordinary L p q)
    {a : BitVec 64} {n : Nat} {d : BitVec (n*8)}
    (cyc : UserCycle Rat fullInventory s t)
    (pc : t.regs._PC = s.regs._PC + 4#64) (g : t.regs.gpr = s.regs.gpr)
    (sp : t.regs.SP_EL0 = q.sp) (vec : ∀ i : Fin 32,
      (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (extra : ExtraKept s.regs t.regs)
    (fr : ∀ b : BitVec 64, b.getLsbD 55 = false → ¬ InFoot a n b →
      el0ReadByte? t b = el0ReadByte? (seeReset s) b)
    (bytes : ∀ j < n, el0ReadByte? t (a + BitVec.ofNat 64 j) = some (d.extractLsb' (8*j) 8))
    (lo : 0x20000000 ≤ a.toNat) (hi : a.toNat + n ≤ 2^55)
    (step : p.pc + 4#64 = q.pc) (gp : p.gpr = q.gpr) (fl : q.flags = none)
    (v0 : q.q0 = p.q0) (v1 : q.q1 = p.q1) :
    Visit L o q (patch m a n d) t :=
  h.advance e cyc (by rw [pc,h.track.ready.atPC,step])
    (g.trans (h.gpr.trans gp)) sp (by simp [fl])
    (h.vector v0 v1 vec) extra (.store lo hi fr) (h.content.store a n d hi fr bytes)
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
