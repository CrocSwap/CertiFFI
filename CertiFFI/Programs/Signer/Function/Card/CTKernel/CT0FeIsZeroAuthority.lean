/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZeroMemory
import CertiFFI.Card.Walk.FormReplay
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.AvoidBl

/-! Preserve setup through the caller prefix, normalization, and caller suffix. -/
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_ret)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk.Listing
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle CertiFFI.Card.Walk.CT0Step
open CertiFFI.Card.Walk.RegionRelLoop CertiFFI.Card.Walk.TwoRunTable
open CtFeIsZeroBlocks CT0Linked CT0CallTiming

open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open CycleKeepsUserOk CycleKeepsUserSplitPT CycleKeepsUserSplitPL S3RebuildCfg S3Rebuild SvebM1b
open IsaWitness.Std.Cycle.InstrFrame
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.FormInventory.formsOpen

open CT0Frames StoreFrame IsaWitness.Std.Mem.Store
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open IsaWitness.Forms.Impl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef

variable {E : Env} {base retPC : BitVec 64} {a s : State} {c : Context} {k : Nat}

structure Entry (E : Env) (base retPC : BitVec 64) (c : Context) (a : State) : Prop where
  atPC : At E (pcAt base 0) a
  setup : Setup c.r0 (seeReset a)
  image : ImageAt c.sec (c.pc CtFeIsZero.listing) 19 (seeReset a)
  norm : ImageAt c.sec (CtFeNormBlocks.pcAt base) CtFeNorm.count (seeReset a)
  trace : ∃ d : TraceData, atSnap a d.start a ∧ d.Valid base E a retPC ∧ PrivateFrame d base c a

theorem Entry.start (e : Entry E base retPC c a) : Start E base retPC a := by
  obtain ⟨d,st,ok,_⟩ := e.trace
  exact ⟨e.atPC,d,st,ok⟩

theorem TraceData.childPtr (d : TraceData) :
    (d.child base).g[0] = (d.before base).sp := by
  simp only [child,CT0CallTiming.linked,before,block0_out,b0_g_7,Vector.getElem_setIfInBounds,
    Nat.reduceEqDiff,↓reduceIte]
  simp only [IsaWitness.Release.Export.KitL1.addSubImmU,IsaWitness.Release.Export.KitL1.awc_add64]
  change (d.before base).sp + 0#64 = _
  exact BitVec.add_zero _

theorem callerBL (x : Site E base retPC)
    (word : CT0Bl.word x.bl.imm = CtFeIsZero.words 8) : Clear (CT0Bl.word x.bl.imm) := by
  rw [word]
  exact formAvoidsOkPL_bl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem normRet : Clear (CtFeNorm.words 26) :=
  formAvoidsOkPL_ret (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem callerGo (x : Site E base retPC)
    (word : CT0Bl.word x.bl.imm = CtFeIsZero.words 8) : CertiFFI.Card.Walk.Continues (CT0Bl.word x.bl.imm) := by
  rw [word]
  exact CertiFFI.Card.Walk.OpStep.continues_of_ok (by decide +kernel)

theorem Entry.callerStep (e : Entry E base retPC c a) (x : Site E base retPC)
    (bl : Clear (CT0Bl.word x.bl.imm)) (go : CertiFFI.Card.Walk.Continues (CT0Bl.word x.bl.imm))
    (hk : k < 18)
    (run : RunG (UserCycle Rat fullInventory) (age k) a s)
    (before : Setup c.r0 (seeReset s)) {u : State} (step : UserCycle Rat fullInventory s u) :
    Setup c.r0 (seeReset u) := by
  obtain ⟨d,st,ok,f⟩ := e.trace
  obtain ⟨reg,cur,ss⟩ := x.snapshot d (by omega) ok e.atPC st run
  exact (d.views x ok f reg cur ss).advance hk bl go before cur step

theorem Entry.front (e : Entry E base retPC c a) (x : Site E base retPC)
    (bl : Clear (CT0Bl.word x.bl.imm)) (go : CertiFFI.Card.Walk.Continues (CT0Bl.word x.bl.imm))
    (hk : k ≤ 9)
    (run : RunG (UserCycle Rat fullInventory) k a s) : Setup c.r0 (seeReset s) := by
  induction k generalizing s with
  | zero => cases run; exact e.setup
  | succ k ih =>
    obtain ⟨u,r,l⟩ := unsnoc run
    exact e.callerStep x bl go (k := k) (by omega)
      (by simpa only [age,show k ≤ 8 by omega,↓reduceIte] using r) (ih (by omega) r) l

theorem Entry.child (e : Entry E base retPC c a) (x : Site E base retPC)
    (bl : Clear (CT0Bl.word x.bl.imm)) (go : CertiFFI.Card.Walk.Continues (CT0Bl.word x.bl.imm))
    (run : RunG (UserCycle Rat fullInventory) 9 a s) :
    Child E base c s := by
  obtain ⟨d,st,ok,f⟩ := e.trace
  obtain ⟨reg,g,start⟩ := childInit x d ok e.atPC st run (by rw [d.childPtr]; exact f.aligned)
  refine ⟨start,e.front x bl go (by decide) run,e.norm.transport reg.walk,?_⟩
  rw [g,d.childPtr]
  apply CT0Destination.carry reg.walk
  exact fun i hi => f.dest i (by omega)

theorem normSetup (x : Site E base retPC) (h : Child E base c a) (hk : k ≤ 27)
    (run : RunG (UserCycle Rat fullInventory) k a s) (back : k = 27 → s.regs.PSTATE.BTYPE = 0#2) : Setup c.r0 (seeReset s) := by
  induction k generalizing s with
  | zero => cases run; exact h.setup
  | succ k ih =>
    obtain ⟨u,r,l⟩ := unsnoc run
    have hu := ih (by omega) r (by omega)
    obtain ⟨_,cur,v⟩ := CT0FeNorm.views x.good x.det x.norm k
      (by change k < 27; omega) a u h.init h.dest r
    by_cases lt : k < 26
    · exact CT0FeNorm.leaf.step CT0FeNorm.checked CT0FeNorm.safe lt hu cur v l
    obtain rfl : k = 26 := by omega
    exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop normRet) l
      (walkRegStep cur.ready normRet l hu.walk) (back rfl)

private theorem someKernel : Nonempty OSWitness.Linux.LinuxK :=
  ⟨by constructor <;> first
    | exact default
    | exact fun _ => ⟨0,0,0,0,0⟩
    | exact ⟨fun _ => ⟨0,0,0,0⟩,fun _ => 0,fun _ => 0,0,fun _ => ⟨0,0,0⟩⟩⟩

/-- After the return the branch type is zero, as after every step of the run. -/
theorem Entry.backZero (e : Entry E base retPC c a) (x : Site E base retPC)
    (run : RunG (UserCycle Rat fullInventory) 36 a s) : s.regs.PSTATE.BTYPE = 0#2 := by
  obtain ⟨d,st,ok,_⟩ := e.trace
  obtain ⟨reg,cur,_⟩ := x.snapshot d (k := 9) (by decide) ok e.atPC st run
  obtain ⟨kernel⟩ := someKernel
  refine reg.zeroAfter 0 kernel x.clears ?_
  rw [e.atPC.1,cur.ready.atPC]
  unfold pcAt
  bv_omega

theorem Entry.atAge (e : Entry E base retPC c a) (x : Site E base retPC)
    (bl : Clear (CT0Bl.word x.bl.imm)) (go : CertiFFI.Card.Walk.Continues (CT0Bl.word x.bl.imm))
    (hk : k < 19)
    (run : RunG (UserCycle Rat fullInventory) (age k) a s) : Setup c.r0 (seeReset s) := by
  by_cases early : k ≤ 8
  · rw [age,ite_eq_left early] at run
    exact e.front x bl go (by omega) run
  have ge : 9 ≤ k := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
  clear ge early
  induction j generalizing s with
  | zero =>
    have split : reached (reached (fun t => t = a) 9) 27 s := by
      rw [reached_add]
      exact ⟨a,rfl,run⟩
    obtain ⟨u,⟨_,rfl,r⟩,rest⟩ := split
    exact normSetup x (e.child x bl go r) (by decide) rest (fun _ => e.backZero x run)
  | succ j ih =>
    let k := 9+j
    change RunG _ (age (k+1)) a s at run
    have eq : age (k+1) = age k + 1 := by
      unfold age
      rw [ite_eq_right (by omega : ¬ k+1 ≤ 8),ite_eq_right (by omega : ¬ k ≤ 8)]
    rw [eq] at run
    obtain ⟨u,r,l⟩ := unsnoc run
    exact e.callerStep x bl go (by omega : k < 18) r (ih (s := u) (by omega) r) l

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
end
