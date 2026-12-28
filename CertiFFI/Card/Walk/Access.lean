/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Scalar
public import CertiFFI.Card.Walk.Memory
public import CertiFFI.Card.Walk.LoadImm
public import CertiFFI.Card.Walk.WriteU
open IsaWitness.Release.Export.KitL1 (onGpr rd64G)
open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left site_bti)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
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

open KitMem KitL1 IsaWitness.Release.Export.KitLdpPost IsaWitness.Release.Export.KitStore Site
open IsaWitness.Release.Export
open IsaWitness.Forms.Impl.LdstKit (dbytes storeData)
namespace Table
variable {a : Table} {s₀ s t : State} {i n : Nat} {b : BitVec 64}

def base (a : Table) (i : Nat) (r : BitVec 5) : BitVec 64 :=
  if r.toNat = 31 then a.sp i else rd64G r (a.gpr i)

theorem At.base (h : a.At s₀ i s) (r : BitVec 5) :
    baseVal r s.regs = a.base i r := by
  unfold baseVal
  rw [h.sp,IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,h.gpr]
  rfl

theorem At.addr (h : a.At s₀ i s) (r : BitVec 5) (off : BitVec 64) :
    storeVAB r off s.regs = a.base i r + off := by
  change baseVal r s.regs + off = _
  rw [h.base]

theorem At.data (h : a.At s₀ i s) (sz : Nat) (r : BitVec 5) :
    storeData sz r s.regs = storeData sz r (onGpr (a.gpr i)) := by
  unfold storeData
  rw [h.gpr]
  rfl

def StackOK (a : Table) (i : Nat) (rn : BitVec 5) : Prop :=
  rn.toNat = 31 → (a.sp i != Align_bits (a.sp i) 16) = false

def Width (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16

structure ReadAt (a : Table) (s₀ : State) (i : Nat) (b : BitVec 64) (n : Nat)
    (d : BitVec (n*8)) : Prop where
  bytes : ∀ j < n, a.view i (b + BitVec.ofNat 64 j) = some (d.extractLsb' (8*j) 8)
  normal : ∀ j < n, ReadReadyView.NormalLeaf (seeReset s₀) (b + BitVec.ofNat 64 j)
  low : b.toNat + n ≤ 2^55

theorem At.bytes (h : a.At s₀ i s) {d : BitVec (n*8)} (read : a.ReadAt s₀ i b n d) :
    ∀ j < n, el0ReadByte? (seeReset s) (b + BitVec.ofNat 64 j) = some (d.extractLsb' (8*j) 8) := by
  intro j hj
  rw [h.view _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)]
  · exact read.bytes j hj
  have bound := read.low
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem At.loadView (h : a.At s₀ i s) (next : a.Next i)
    {see : Int} {dsz : Nat} {rn : BitVec 5} {off : BitVec 64}
    {d : BitVec (dbytes dsz * 8)}
    (addr : a.base i rn + off = b) (sp : a.StackOK i rn) (sz : Width (dbytes dsz))
    (read : a.ReadAt s₀ i b (dbytes dsz) d) (al : Mem.Store.isAligned b (dbytes dsz) = true) :
    LoadView s (a.word i) see dsz rn off d := by
  refine ⟨next.nr,formAvoidsOkPL_append_left next.cont.av,?_,h.cur.sep,
    by rw [h.sp]; exact sp,sz,by rw [h.base,addr]; exact h.bytes read,
    by rw [h.base,addr]; exact fun j hj => h.walk.normal (read.normal j hj),
    by rw [h.base,addr]; exact read.low,by rw [h.base,addr]; exact al⟩
  rintro u ⟨f,draw,reach⟩
  obtain ⟨_,_,_,B⟩ := h.cur.ready.start
  exact site_bti IsaWitness.Export.S4.s4_fetchInstr see B.H reach h.cur.bt

theorem At.writeGuard (h : a.At s₀ i s) (next : a.Next i) {rn : BitVec 5}
    {v : BitVec 64} (addr : v = b) (sp : a.StackOK i rn) (sz : Width n)
    (access : StoreAccess s₀ b n) (al : Mem.Store.isAligned b n = true) :
    WriteGuard s (a.word i) rn v n := by
  subst v
  have ok := access.carry h.walk
  exact ⟨next.nr,formAvoidsOkPL_append_left next.cont.av,h.cur.bt,h.cur.small,h.cur.sep,
    ok.alias,by rw [h.sp]; exact sp,ok.wr,al,sz,ok.low⟩

theorem At.load (h : a.At s₀ i s) (good : a.Valid) (next : a.Next i)
    {rt : BitVec 5} {v : BitVec 64} (r : LoadPost s t rt v)
    (pc : a.pc i + 4#64 = a.pc (i+1)) (gp : (a.gpr i).setIfInBounds rt.toNat v = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1)) (view : a.view i = a.view (i+1)) (test : a.test (i+1) t) :
    a.Run 1 s t ∧ a.At s₀ (i+1) t :=
  h.plain good next r.cycle r.kept.2 r.kept.1.2.2.2.2.2.2 r.frame
    (by rw [r.pc,h.pc,pc]) (by rw [r.gpr,h.gpr,gp])
    (r.kept.1.1.trans (h.sp.trans sp)) view test

end Table
end CertiFFI.Card.Walk
end
