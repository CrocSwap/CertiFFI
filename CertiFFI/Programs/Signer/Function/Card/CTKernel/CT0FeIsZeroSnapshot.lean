/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZeroRoute
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeIsZeroBlocks

/-! Recover the instruction and snapshot at every caller position. -/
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


variable {E : Env} {base retPC : BitVec 64} {a s : State} {k : Nat}

def snap (d : TraceData) (a : State) (base : BitVec 64) (k : Nat) : State → Prop :=
  if k ≤ 8 then
    block0State a base d.start.g d.start.sp d.start.fl d.start.V d.a d.b d.c d.d k
  else
    let q := d.norm base
    block1State a base q.g q.sp none q.V d.i d.j d.k d.l d.fp d.lr (k-9)

theorem Site.mem (x : Site E base retPC) (hk : k < 19) :
    E.code (pcAt base k) (instr x.bl.imm k) := by
  unfold instr
  split
  · subst k
    have h := x.bl.site.mem
    rw [← x.bl.site.enc] at h
    exact h
  by_cases e : k = 18
  · subst k; exact x.last
  apply x.code.1
  simp [blockIndices]
  omega

theorem Site.timedPrefix (x : Site E base retPC) (d : TraceData) (hk : k < 19)
    (ok : d.Valid base E a retPC) :
    Timed (age k) E (pcAt base 0) (pcAt base k) (atSnap a d.start) (snap d a base k) := by
  by_cases h : k ≤ 8
  · simp only [age,snap,h,↓reduceIte]
    by_cases z : k = 0
    · subst k
      exact fun s ha st => ⟨s,.zero _,Region.Run.refl _ _,ha,st⟩
    have b := block0Prefix E x.good x.det a base _ _ _ _ _ _ _ _ x.code ok.pre k (by omega) h
    rw [Nat.zero_add] at b
    exact b
  have front := d.throughNorm base x.good x.det x.code x.norm x.bl ok
  by_cases z : k = 9
  · subst k
    exact front
  have b := block1Prefix E x.good x.det a base _ _ _ _ _ _ _ _ _ _ x.code ok.post
    (k-9) (by omega) (by omega)
  have all := front.seq b
  rw [show 9 + (k-9) = k by omega,show 36 + (k-9) = age k by simp [age,h]; omega] at all
  simp only [snap,h,↓reduceIte]
  exact all

theorem Site.snapshot (x : Site E base retPC) (d : TraceData) (hk : k < 19)
    (ok : d.Valid base E a retPC) (ha : At E (pcAt base 0) a) (st : atSnap a d.start a)
    (run : RunG (UserCycle Rat fullInventory) (age k) a s) :
    Region.Run E (age k) a s ∧ Cursor E.code s (pcAt base k) (instr x.bl.imm k) ∧
      snap d a base k s := by
  exact CT0TimedLeaf.prefixRun x.det (x.timedPrefix d hk ok) (x.mem hk) ha st run

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
end
