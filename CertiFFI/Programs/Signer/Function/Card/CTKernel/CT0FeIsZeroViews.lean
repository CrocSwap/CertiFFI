/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZeroRoute
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeIsZeroBlocks

/-! Carry caller memory views into the decoder and the walk environment. -/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (calls_of_btiL formAvoidsOkPL_mem)
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL)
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
set_option maxHeartbeats 5000000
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

def Clear (w : BitVec 32) : Prop :=
  FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (_root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs ++ g4Locs)) w

def MemClear (w : BitVec 32) : Prop :=
  FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ _root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs) w

theorem memClear (imm : BitVec 26) {k : Nat} (h : readAt k ∨ writeAt k) :
    MemClear (instr imm k) := by
  rcases h with (rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl) <;>
    simp only [instr, Nat.reduceEqDiff, ↓reduceIte] <;>
    exact formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem regClear {imm : BitVec 26} (bl : Clear (CT0Bl.word imm)) {k : Nat}
    (hk : k < 18) (hl : ¬ readAt k) (hs : ¬ writeAt k) : Clear (instr imm k) := by
  unfold readAt at hl
  unfold writeAt at hs
  have h : k = 8 ∨ k = 0 ∨ k = 3 ∨ k = 6 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
      k = 15 ∨ k = 16 ∨ k = 17 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bl
  all_goals
    simp only [instr,Nat.reduceEqDiff,↓reduceIte]
    exact formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem loadCheck (imm : BitVec 26) {k : Nat} (h : readAt k) :
    classifyForm (instr imm k) = some LdpOffset.form ∧
    LdpOffset.encode (loadOp k) = instr imm k ∧
    (loadOp k).Rt.toNat ≠ 31 ∧ (loadOp k).Rt2.toNat ≠ 31 ∧
    IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (instr imm k) = true := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp only [instr,Nat.reduceEqDiff,↓reduceIte] <;> decide +kernel

theorem storeCheck (imm : BitVec 26) {k : Nat} (h : writeAt k) :
    classifyForm (instr imm k) = some StpOffset.form ∧
    StpOffset.encode (storeOp k) = instr imm k := by
  rcases h with rfl|rfl|rfl <;> simp only [instr,Nat.reduceEqDiff,↓reduceIte] <;> decide +kernel

def pairAddr (x : LdpOffset.Fields) (s : State) :=
  IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpOffset.offset x

structure Views (E : Env) (c : Context) (k : Nat) (s : State) : Prop where
  read : readAt k → stackOK s.regs.SP_EL0 (loadOp k).Rn ∧
    PairSource (seeReset s) (pairAddr (loadOp k) s) ∧
    ∃ lo hi, LineCert.LdpView (pairAddr (loadOp k) s) lo hi (seeReset s)
  write : writeAt k → stackOK s.regs.SP_EL0 (storeOp k).Rn ∧
    WriteNormalOK E s (pairVa (storeOp k) s) 16 ∧ isAligned (pairVa (storeOp k) s) 8 = true ∧
    Destination (fun a => ¬ c.sec a) (seeReset s) (pairVa (storeOp k) s) 16

variable {E : Env} {c : Context} {s t : State} {k : Nat} {imm : BitVec 26} {pc : BitVec 64}

theorem Views.auth (v : Views E c k s) (cur : Cursor E.code s pc (instr imm k))
    (p : Physical c.sec c.r0 (seeReset s)) :
    AuthorityFor c.sec c.r0 (mask k) (instr imm k) (extra c k) s := by
  unfold extra
  split
  · rename_i hl
    obtain ⟨sp,src,_⟩ := v.read hl
    refine loadAuth _ _ cur p sp ?_
    unfold IsaWitness.Release.TwoRun.LdpExact.addr IsaWitness.Release.Export.KitLdpExact.address IsaWitness.Release.TwoRun.LdpExact.seen seeReset
    rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see, IsaWitness.Release.Export.KitLdpPost.baseVal_see]
    exact src
  split
  · rename_i hs
    obtain ⟨sp,wr,al,dst⟩ := v.write hs
    refine storeAuth _ _ cur p sp ?_ ?_ ?_ <;> rw [CT0Stp.addrReset]
    · exact wr
    · exact al
    exact dst
  exact coreAuth _ cur p

theorem continuesAt {imm : BitVec 26} (bl : CertiFFI.Card.Walk.Continues (CT0Bl.word imm)) {k : Nat}
    (hk : k < 18) : CertiFFI.Card.Walk.Continues (instr imm k) := by
  by_cases h : k = 8
  · subst h
    exact bl
  rw [instr,ite_eq_right h]
  have all : (List.range 18).all (fun k =>
      decide (k = 8) || CertiFFI.Card.Walk.OpStep.wordContinuesOk (CtFeIsZero.words k)) = true := by
    decide +kernel
  have ok := List.all_eq_true.mp all k (List.mem_range.mpr hk)
  simp only [h,decide_false,Bool.false_or] at ok
  exact CertiFFI.Card.Walk.OpStep.continues_of_ok ok

theorem Views.advance (v : Views E c k s) (hk : k < 18)
    (bl : Clear (CT0Bl.word imm)) (go : CertiFFI.Card.Walk.Continues (CT0Bl.word imm)) (hu : Setup c.r0 (seeReset s))
    (cur : Cursor E.code s pc (instr imm k)) (last : UserCycle Rat fullInventory s t) :
    Setup c.r0 (seeReset t) := by
  by_cases hl : readAt k
  · obtain ⟨sp,_,lo,hi,view⟩ := v.read hl
    obtain ⟨cf,enc,rt,rt2,nr⟩ := loadCheck imm hl
    obtain ⟨sf,ov,_⟩ := readCheck hl
    have av := memClear imm (.inl hl)
    have drop := IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av
    have ag := pairAgreeBase (x := loadOp k) (lo := lo) (hi := hi) cur.ready
      ⟨cf,enc,sf,ov,rt,rt2,nr,drop,cur.bt,sp,view⟩ last
    exact hu.step cur.ready drop last (walkStep cur.ready av (fun _ h => h) ag last hu.walk)
      (zeroStep cur.ready (continuesAt go hk) last)
  by_cases hs : writeAt k
  · obtain ⟨sp,wr,al,_⟩ := v.write hs
    have av := memClear imm (.inr hs)
    obtain ⟨sf,ov,_⟩ := writeCheck hs
    obtain ⟨cf,enc⟩ := storeCheck imm hs
    have site := CT0ScCmov.storeSiteBase cur sp wr al
    have ag := storeAgree cur.ready cf enc sf ov site last
    exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) last
      (walkStep cur.ready av (fun _ h => h) ag last hu.walk)
      (zeroStep cur.ready (continuesAt go hk) last)
  have av := regClear bl hk hl hs
  exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) last
    (walkRegStep cur.ready av last hu.walk)
      (zeroStep cur.ready (continuesAt go hk) last)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
end
