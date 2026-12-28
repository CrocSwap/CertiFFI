/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZeroSnapshot
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZeroViews

/-! Derive all caller memory views from the generated block obligations. -/
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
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
set_option maxHeartbeats 1200000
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

/-- Alignment of the input and scratch pointers, and privacy of the
48-byte frame (32 bytes of temporary data and the saved FP/LR). -/
structure PrivateFrame (d : TraceData) (base : BitVec 64) (c : Context) (a : State) : Prop where
  input : d.start.g[0].toNat % 8 = 0
  aligned : (d.norm base).sp.toNat % 8 = 0
  dest : Destination (fun p => ¬ c.sec p) (seeReset a) (d.before base).sp 48

private theorem frameDest {c : Context} {p : BitVec 64}
    (dst : Destination (fun q => ¬ c.sec q) (seeReset a) p 48)
    (off : Nat) (fit : off + 16 ≤ 48) :
    Destination (fun q => ¬ c.sec q) (seeReset a) (p + BitVec.ofNat 64 off) 16 := by
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact dst (off + i) (by omega)

private theorem shifted {p off : BitVec 64} (hp : p.toNat % 8 = 0)
    (ho : off.toNat % 8 = 0) : (p + off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  omega

private theorem TraceData.ptr (d : TraceData) :
    (b0_g_4 base d.start.g d.start.sp d.start.fl d.start.V d.a d.b d.c d.d)[0] =
      d.start.g[0] := by
  simp only [b0_g_4,b0_g_2,Vector.getElem_setIfInBounds,Nat.reduceEqDiff,↓reduceIte]

theorem TraceData.views {c : Context} (d : TraceData) (x : Site E base retPC)
    (ok : d.Valid base E a retPC) (frame : PrivateFrame d base c a)
    (reg : Region.Run E (age k) a s)
    (cur : Cursor E.code s (pcAt base k) (instr x.bl.imm k))
    (ss : snap d a base k s) : Views E c k s := by
  constructor
  · intro h
    have input' := frame.input
    have second := frame.input
    rw [← d.ptr (base := base)] at second
    have hs₀ : stackOK (d.before base).sp 0#5 := by intro h; contradiction
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals
      simp only [snap,Nat.reduceLeDiff,↓reduceIte,Nat.reduceSub,block0State,block1State] at ss
      unfold pairAddr
      rw [ss.2.2.1,baseVal_of_atState ss]
    case' inl => have rd := ok.pre.hRead_1; have al := input'; have hs := hs₀
    case' inr.inl => have rd := ok.pre.hRead_5; have al := second; have hs := hs₀
    case' inr.inr.inl => have rd := ok.post.hRead_9; have al := frame.aligned; have hs := ok.post.hSp_9
    case' inr.inr.inr.inl => have rd := ok.post.hRead_10; have al := frame.aligned; have hs := ok.post.hSp_10
    case' inr.inr.inr.inr => have rd := ok.post.hRead_11; have al := frame.aligned; have hs := ok.post.hSp_11
    all_goals
      refine ⟨hs,sourceOfRead ss rd ?_,_,_,ldpView_of_atState cur ss rd⟩
      exact shifted al (by decide +kernel)
  · intro h
    have carry : ∀ b, WriteNormalOK E a b 16 → WriteNormalOK E s b 16 := by
      intro b wr
      exact ⟨⟨wr.access.carry reg.walk,wr.inW⟩,fun j hj => reg.walk.normal (wr.normal j hj)⟩
    rcases h with rfl|rfl|rfl <;>
      simp only [snap,Nat.reduceLeDiff,↓reduceIte,block0State] at ss <;>
      unfold pairVa <;> rw [ss.2.2.1,baseVal_of_atState ss]
    case' inl => have wr := ok.pre.hWr_2; have al := ok.pre.hAl_2; have dst := frameDest (c := c) frame.dest 32 (by decide)
    case' inr.inl => have wr := ok.pre.hWr_4; have al := ok.pre.hAl_4; have dst := frameDest (c := c) frame.dest 0 (by decide)
    case' inr.inr => have wr := ok.pre.hWr_7; have al := ok.pre.hAl_7; have dst := frameDest (c := c) frame.dest 16 (by decide)
    all_goals exact ⟨ok.pre.hSp_2,carry _ wr,al,CT0Destination.carry reg.walk dst⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
end
