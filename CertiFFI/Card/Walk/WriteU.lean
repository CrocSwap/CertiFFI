/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Site.Sites
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Card.Walk.StpPre
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (UserKeptV1)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.KitMem (InFoot WriteNoAlias)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full)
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
open Forms.LoadStore IsaWitness.Release.Export.KitStore KitMem
open CertiFFI.Card.Walk.Site
open IsaWitness.Forms.Impl.LdstKit (dbytes storeData)
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts

structure WriteGuard (s : State) (w : BitVec 32) (rn : BitVec 5) (va : BitVec 64) (n : Nat) : Prop where
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : BranchOk s
  oa : ∀ c, cfgAt (seeReset s) s.regs._PC = some c → c.oaBits < 56
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  na : WriteNoAlias (seeReset s) va n
  sp : rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  wr : ∀ i < n, (el0Write? (seeReset s) (va + BitVec.ofNat 64 i)).isSome
  al : Mem.Store.isAligned va n = true
  size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16
  low : va.toNat + n ≤ 2 ^ 55

structure WritePost (s t : State) (va : BitVec 64) (n : Nat) (v : BitVec (n * 8)) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  kept : UserKeptV1 s.regs t.regs
  pc : t.regs._PC = s.regs._PC + 4#64
  gpr : t.regs.gpr = s.regs.gpr
  frame : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot va n q →
    el0ReadByte? t q = el0ReadByte? (seeReset s) q
  bytes : ∀ j < n, el0ReadByte? t (va + BitVec.ofNat 64 j) = some (v.extractLsb' (8 * j) 8)

theorem storeU {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (enc : D.encode x = w)
    (sz : Nat) (rn rt : BitVec 5) (off : BitVec 64)
    (he : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg sz rn rt off)
    (g : WriteGuard s w rn (storeVAB rn off s.regs) (dbytes sz)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB rn off s.regs) (dbytes sz)
        (Sail.BitVec.castWidth (storeData sz rt s.regs)) := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site := siteStoreUB_of_view (inv := fullInventory) (hCL := IsaWitness.Export.C2.cfgAtControlLocal)
    (hS4 := IsaWitness.Export.S4.s4_fetchInstr) w see sz rn off B.H g.bt g.sep g.sp g.wr g.al g.size g.low
  have arm := LineCert.armStoreUB (real := Rat) I₀ rfl fullInventory
    IsaWitness.Export.S4.s4_fetchInstr (fun _ _ h => h) H w D hdata cf E see ks hc x enc sz rn rt off he site
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have rd := CertiFFI.Card.Walk.Ready.line r (site := LineCert.siteStoreUB w see sz rn off) site
  obtain ⟨hp, hg, hk, hf, hb⟩ := storeStepB I₀ rfl fullInventory
    (fun _ => w) (fun _ => LineCert.siteStoreUB w see sz rn off)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 D hdata cf E see ks hc x enc sz rn rt off he (fun _ h => h) s t rd cyc g.sep g.na cfg
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hk, hp, hg, hf, hb⟩

theorem strU {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StrImmU.Fields) (cf : classifyForm w = some StrImmU.form)
    (enc : StrImmU.encode x = w)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (StrImmU.offset x) s.regs) (dbytes (StrImmU.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (StrImmU.offset x) s.regs) (dbytes (StrImmU.dsz x))
        (Sail.BitVec.castWidth (storeData (StrImmU.dsz x) x.Rt s.regs)) :=
  storeU r StrImmU.data rfl cf StrImmU.execSpec StrImmU.form.seeIndex
    [4525,4526,4527] rfl x enc (StrImmU.dsz x) x.Rn x.Rt (StrImmU.offset x) rfl g

theorem strbU {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StrbImmU.Fields) (cf : classifyForm w = some StrbImmU.form)
    (enc : StrbImmU.encode x = w)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (StrbImmU.offset x) s.regs) (dbytes (StrbImmU.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (StrbImmU.offset x) s.regs) (dbytes (StrbImmU.dsz x))
        (Sail.BitVec.castWidth (storeData (StrbImmU.dsz x) x.Rt s.regs)) :=
  storeU r StrbImmU.data rfl cf StrbImmU.execSpec StrbImmU.form.seeIndex
    [4534,4535,4536] rfl x enc (StrbImmU.dsz x) x.Rn x.Rt (StrbImmU.offset x) rfl g

theorem strhU {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StrhImmU.Fields) (cf : classifyForm w = some StrhImmU.form)
    (enc : StrhImmU.encode x = w)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (StrhImmU.offset x) s.regs) (dbytes (StrhImmU.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (StrhImmU.offset x) s.regs) (dbytes (StrhImmU.dsz x))
        (Sail.BitVec.castWidth (storeData (StrhImmU.dsz x) x.Rt s.regs)) :=
  storeU r StrhImmU.data rfl cf StrhImmU.execSpec StrhImmU.form.seeIndex
    [4543,4544,4545] rfl x enc (StrhImmU.dsz x) x.Rn x.Rt (StrhImmU.offset x) rfl g

end CertiFFI.Card.Walk
end
