/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Access
public import CertiFFI.Card.Walk.StpPre
public import CertiFFI.Card.Walk.WritePair
open IsaWitness.Release.Export.KitL1 (onGpr)
open IsaWitness.Release.Export.KitMem (InFootX)
open IsaWitness.Release.Export.SvebM1b (ExtraKept UserKeptV1 formAvoidsOkPL_append_left)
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

open KitMem KitL1 Forms.LoadStore Site
open IsaWitness.Forms.Impl.LdstKit (dbytes storeData)
namespace Table
variable {a : Table} {s₀ s t : State} {i n : Nat} {b : BitVec 64}

structure WriteAt (a : Table) (s₀ : State) (b : BitVec 64) (n : Nat) : Prop where
  access : StoreAccess s₀ b n
  incl : ∀ q, InFootX b n q → a.writes q

def updated (a : Table) (i : Nat) (b : BitVec 64) (n : Nat) (d : BitVec (n*8)) : Bytes :=
  patch (a.view i) b n (fun j => d.extractLsb' (8*j) 8)

theorem At.stored (h : a.At s₀ i s) (good : a.Valid) (next : a.Next i)
    (store : a.WriteAt s₀ b n) {d : BitVec (n*8)}
    (cycle : UserCycle Rat fullInventory s t) (extra : ExtraKept s.regs t.regs)
    (vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128)
    (out : Outside s t b n)
    (bytes : ∀ j < n, el0ReadByte? t (b + BitVec.ofNat 64 j) = some (d.extractLsb' (8*j) 8))
    (pc : t.regs._PC = a.pc (i+1)) (gp : t.regs.gpr = a.gpr (i+1))
    (sp : t.regs.SP_EL0 = a.sp (i+1)) (view : a.updated i b n d = a.view (i+1))
    (test : a.test (i+1) t) : a.Run 1 s t ∧ a.At s₀ (i+1) t := by
  refine h.advance good next.inRange next.cont
    ⟨cycle,extra,vec,out.frame store.incl⟩ ⟨pc,gp,sp,?_,test⟩
  rw [← view]
  exact out.view h.view store.access.low bytes

theorem writeScalar (good : a.Valid) (next : a.Next i) (x : StrImmU.Fields)
    (cf : classifyForm (a.word i) = some StrImmU.form)
    (enc : StrImmU.encode x = a.word i)
    (store : a.WriteAt s₀ b (dbytes (StrImmU.dsz x)))
    (addr : a.base i x.Rn + StrImmU.offset x = b)
    (stack : a.StackOK i x.Rn) (sz : Width (dbytes (StrImmU.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrImmU.dsz x)) = true)
    (pc : a.pc i + 4#64 = a.pc (i+1)) (gp : a.gpr i = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1))
    (view : a.updated i b (dbytes (StrImmU.dsz x))
      (Sail.BitVec.castWidth (storeData (StrImmU.dsz x) x.Rt (onGpr (a.gpr i)))) = a.view (i+1))
    (test : ∀ s t, a.At s₀ i s → UserKeptV1 s.regs t.regs → a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  have eq := (h.addr x.Rn (StrImmU.offset x)).trans addr
  obtain ⟨t,_,_,r⟩ := strU h.cur.ready x cf enc
    (h.writeGuard next eq stack sz store.access al)
  rw [eq,h.data] at r
  exact ⟨t,h.stored good next store r.cycle r.kept.2 r.kept.1.2.2.2.2.2.2 r.frame r.bytes
    (by rw [r.pc,h.pc,pc]) (r.gpr.trans (h.gpr.trans gp)) (r.kept.1.1.trans (h.sp.trans sp))
    view (test s t h r.kept)⟩

theorem writeHalf (good : a.Valid) (next : a.Next i) (x : StrhImmU.Fields)
    (cf : classifyForm (a.word i) = some StrhImmU.form)
    (enc : StrhImmU.encode x = a.word i)
    (store : a.WriteAt s₀ b (dbytes (StrhImmU.dsz x)))
    (addr : a.base i x.Rn + StrhImmU.offset x = b)
    (stack : a.StackOK i x.Rn) (sz : Width (dbytes (StrhImmU.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrhImmU.dsz x)) = true)
    (pc : a.pc i + 4#64 = a.pc (i+1)) (gp : a.gpr i = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1))
    (view : a.updated i b (dbytes (StrhImmU.dsz x))
      (Sail.BitVec.castWidth (storeData (StrhImmU.dsz x) x.Rt (onGpr (a.gpr i)))) = a.view (i+1))
    (test : ∀ s t, a.At s₀ i s → UserKeptV1 s.regs t.regs → a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  have eq := (h.addr x.Rn (StrhImmU.offset x)).trans addr
  obtain ⟨t,_,_,r⟩ := strhU h.cur.ready x cf enc
    (h.writeGuard next eq stack sz store.access al)
  rw [eq,h.data] at r
  exact ⟨t,h.stored good next store r.cycle r.kept.2 r.kept.1.2.2.2.2.2.2 r.frame r.bytes
    (by rw [r.pc,h.pc,pc]) (r.gpr.trans (h.gpr.trans gp)) (r.kept.1.1.trans (h.sp.trans sp))
    view (test s t h r.kept)⟩

theorem writeByte (good : a.Valid) (next : a.Next i) (x : StrbImmU.Fields)
    (cf : classifyForm (a.word i) = some StrbImmU.form)
    (enc : StrbImmU.encode x = a.word i)
    (store : a.WriteAt s₀ b (dbytes (StrbImmU.dsz x)))
    (addr : a.base i x.Rn + StrbImmU.offset x = b)
    (stack : a.StackOK i x.Rn) (sz : Width (dbytes (StrbImmU.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrbImmU.dsz x)) = true)
    (pc : a.pc i + 4#64 = a.pc (i+1)) (gp : a.gpr i = a.gpr (i+1))
    (sp : a.sp i = a.sp (i+1))
    (view : a.updated i b (dbytes (StrbImmU.dsz x))
      (Sail.BitVec.castWidth (storeData (StrbImmU.dsz x) x.Rt (onGpr (a.gpr i)))) = a.view (i+1))
    (test : ∀ s t, a.At s₀ i s → UserKeptV1 s.regs t.regs → a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  have eq := (h.addr x.Rn (StrbImmU.offset x)).trans addr
  obtain ⟨t,_,_,r⟩ := strbU h.cur.ready x cf enc
    (h.writeGuard next eq stack sz store.access al)
  rw [eq,h.data] at r
  exact ⟨t,h.stored good next store r.cycle r.kept.2 r.kept.1.2.2.2.2.2.2 r.frame r.bytes
    (by rw [r.pc,h.pc,pc]) (r.gpr.trans (h.gpr.trans gp)) (r.kept.1.1.trans (h.sp.trans sp))
    view (test s t h r.kept)⟩

theorem pushPair (good : a.Valid) (next : a.Next i) (x : StpPre.Fields)
    (cf : classifyForm (a.word i) = some StpPre.form)
    (enc : StpPre.encode x = a.word i) (sf : x.sf = 1#1)
    (ov : StpPre.ovST x = false) (rn : x.Rn = 31#5)
    (store : a.WriteAt s₀ b 16)
    (addr : a.base i x.Rn + StpPre.offset x = b)
    (stack : a.StackOK i x.Rn) (al : Mem.Store.isAligned b 16 = true)
    (pc : a.pc i + 4#64 = a.pc (i+1)) (gp : a.gpr i = a.gpr (i+1))
    (sp : b = a.sp (i+1))
    (view : a.updated i b 16 (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt (onGpr (a.gpr i)))
      (storeData 64 x.Rt2 (onGpr (a.gpr i)))) = a.view (i+1))
    (test : ∀ t, a.test (i+1) t) : a.Block s₀ i 1 := by
  intro s h
  have eq : pairAddr s x = b := by unfold pairAddr; rw [h.base,addr]
  have wr := store.access.carry h.walk
  obtain ⟨t,_,_,r⟩ := stpPre (x := x) h.cur.ready
    ⟨cf,enc,sf,ov,rn,next.nr,formAvoidsOkPL_append_left next.cont.av,h.cur.bt,h.cur.small,
      h.cur.sep,by rw [eq]; exact wr.alias,by rw [h.sp]; exact stack (by rw [rn]; rfl),
      by rw [eq]; exact wr.wr,by rw [eq]; exact al,by rw [eq]; exact wr.low⟩
  have out := r.frame
  have bytes := r.bytes
  rw [eq] at out
  rw [eq,h.data,h.data] at bytes
  exact ⟨t,h.stored good next store r.cycle r.extra r.vec out bytes
    (by rw [r.pc,h.pc,pc]) (r.gpr.trans (h.gpr.trans gp)) (r.sp.trans (eq.trans sp))
    view (test t)⟩

end Table
end CertiFFI.Card.Walk
end
