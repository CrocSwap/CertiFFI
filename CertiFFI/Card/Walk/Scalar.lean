/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Step
public import CertiFFI.Card.Walk.AddSub
public import CertiFFI.Card.Walk.Orr
public import CertiFFI.Card.Walk.Shift
public import CertiFFI.Card.Walk.Ubfm
public import CertiFFI.Card.Walk.LogicalImm
public import CertiFFI.Card.Walk.Subs
public import CertiFFI.Card.Walk.Immediate
public import CertiFFI.Card.Walk.CallFrames
open IsaWitness.Release.Export.KitL1 (op64U)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (ExtraKept btLocs eretTop)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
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

open KitMem KitL1 Site
namespace Table
variable {a : Table} {s₀ s t : State} {i : Nat}

theorem At.op64 (h : a.At s₀ i s) (n : BitVec 5) :
    op64U n (projRegs s) = if k : n.toNat < 31 then (a.gpr i)[n.toNat] else a.sp i := by
  unfold op64U
  split
  · change s.regs.gpr[_] = _
    rw [h.gpr]
    rfl
  · exact h.sp

theorem At.userPC (h : a.At s₀ i s) : (projRegs s).pc = a.pc i := by
  simp [projRegs,h.cur.ready.el,h.pc]

structure Next (a : Table) (i : Nat) : Prop where
  inRange : i+1 < a.len
  cont : Continues (a.word i)
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (a.word i) = true

theorem Valid.checked (_good : a.Valid) (i : Nat) (w : BitVec 32) (n : Nat)
    (len : n = a.len) (word : w = a.word i) (hi : i+1 < n)
    (ck : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) w)
    (ne : w.extractLsb' 12 20 ≠ eretTop) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) :
    a.Next i := by
  subst w n
  exact ⟨hi,ck.cont rfl ne,nr⟩

theorem At.plain (h : a.At s₀ i s) (good : a.Valid) (next : a.Next i)
    (cycle : UserCycle Rat fullInventory s t)
    (extra : ExtraKept s.regs t.regs)
    (vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128)
    (frame : ∀ q : BitVec 64, q.getLsbD 55 = false →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (pc : t.regs._PC = a.pc (i+1)) (gp : t.regs.gpr = a.gpr (i+1))
    (sp : t.regs.SP_EL0 = a.sp (i+1)) (v : a.view i = a.view (i+1))
    (test : a.test (i+1) t) : a.Run 1 s t ∧ a.At s₀ (i+1) t := by
  refine h.advance good next.inRange next.cont ⟨cycle,extra,vec,?_⟩ ⟨pc,gp,sp,?_,test⟩
  · intro q lo _
    exact (frame q lo).trans (el0ReadByte_seeReset s q)
  · intro q hq
    rw [el0ReadByte_seeReset,frame q hq.low,h.view q hq,v]

def Flags (t : State) (fl : BitVec 4) : Prop :=
  t.regs.PSTATE.N = Sail.BitVec.extractLsb fl 3 3 ∧
  t.regs.PSTATE.Z = Sail.BitVec.extractLsb fl 2 2 ∧
  t.regs.PSTATE.C = Sail.BitVec.extractLsb fl 1 1 ∧
  t.regs.PSTATE.V = Sail.BitVec.extractLsb fl 0 0

theorem At.reg {d : Nat} {v : BitVec 64} {fl : BitVec 4}
    (h : a.At s₀ i s) (good : a.Valid) (next : a.Next i) (r : RegPost s t (a.word i) d v fl)
    (pc : a.pc i + 4#64 = a.pc (i+1))
    (gp : (a.gpr i).setIfInBounds d v = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1)) (view : a.view i = a.view (i+1))
    (test : ∀ u, Flags u fl → a.test (i+1) u) : a.Run 1 s t ∧ a.At s₀ (i+1) t :=
  h.plain good next r.cycle r.extra r.vec (fun q _ => r.frame q)
    (by rw [r.out.1,h.pc,pc]) (by rw [r.out.2.1,h.gpr,gp])
    (r.out.2.2.2.1.trans (h.sp.trans sp)) view (test t r.out.2.2.1)

end Table
end CertiFFI.Card.Walk
end
