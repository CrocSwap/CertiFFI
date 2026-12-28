/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScToBytesChecks
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScToBytesBlocks


/-! Execution and memory views for the ScToBytes leaf. -/
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScToBytes
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.ScalarStore
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CT0KernelEnv CT0ScIsZero
open CertiFFI.Card.Walk.Listing
open IsaWitness.Forms.Impl IsaWitness.Release.TwoRun
open CT0LdpCard CT0HundCard
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 7000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config




open CtScToBytes CT0ByteLeaf
open CtScToBytesBlocks
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)

def Start (E : Env) (base retPC : BitVec 64) (a : State) : Prop :=
  At E (pcAt base 0) a ∧
  a.regs.gpr[1].toNat % 8 = 0 ∧
  ∃ g sp fl V x1 y1 x16 y16,
    atState a g sp fl V a ∧ Block0Ok E a base g sp fl V x1 y1 x16 y16 ∧
    (block0_out base g sp fl V x1 y1 x16 y16).g[30] = retPC

theorem progress {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) :
    ∀ k, k < CtScToBytes.count → ∀ s, reached (Start E base retPC) k s →
      ∃ t, UserCycle Rat fullInventory s t := by
  apply reached_progress
  intro a h
  obtain ⟨ha, _, g, sp, fl, V, x1, y1, x16, y16, st, ok, lr⟩ := h
  have body := block0Timed E good det a base g sp fl V x1 y1 x16 y16 code ok
  obtain ⟨t, run, _⟩ := CT0TimedLeaf.returnRun good det body
    (code 91 (by decide)) back lr ha st
  exact ⟨t, run⟩

theorem views {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base) {sec : Nat → Prop}
    (k : Nat) (hk : k < CtScToBytes.count) (a s : State) (start : Start E base retPC a)
    (normal : ∀ i < 32, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset a) (a.regs.gpr[0] + BitVec.ofNat 64 i))
    (d : Destination (fun p => ¬ sec p) (seeReset a) a.regs.gpr[0] 32)
    (run : RunG (UserCycle Rat fullInventory) k a s) :
    Region.Run E k a s ∧ Cursor E.code s (pcAt base k) (CtScToBytes.words k) ∧ leaf.Views E sec k s := by
  change k < 92 at hk
  obtain ⟨ha, al1, g, sp, fl, V, x1, y1, x16, y16, st, ok, _⟩ := start
  rw [st.2.1] at d normal al1
  have facts : Region.Run E k a s ∧ At E (pcAt base k) s ∧
      block0State a base g sp fl V x1 y1 x16 y16 k s := by
    by_cases z : k = 0
    · subst k
      cases run
      exact ⟨Region.Run.refl _ _, ha, st⟩
    obtain ⟨u, r, reg, hat, hst⟩ := block0Prefix E good det a base g sp fl V x1 y1 x16 y16
      code ok k (by omega) (by omega) a ha st
    cases same_run run r
    rw [Nat.zero_add] at hat
    exact ⟨reg, hat, hst⟩
  obtain ⟨reg, ⟨_, w, hw, cur⟩, ss⟩ := facts
  rw [det _ _ _ hw (code k hk)] at cur
  refine ⟨reg, cur, ?_, ?_⟩
  · intro h
    rcases h with rfl | rfl
    · change atState a (b0_g_1 base g sp fl V x1 y1 x16 y16) sp _ V s at ss
      change PairSource _ (s.regs.gpr[1] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[1] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, x1, y1, ldpView_of_atState cur ss ok.hRead_1⟩
      apply sourceOfRead ss ok.hRead_1
      change ((b0_g_1 base g sp fl V x1 y1 x16 y16)[1] + 0#64).toNat % 8 = 0
      have hx : (b0_g_1 base g sp fl V x1 y1 x16 y16)[1] = g[1] := by
        simp only [b0_g_1,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      simpa using al1
    · change atState a (b0_g_16 base g sp fl V x1 y1 x16 y16) sp _ V s at ss
      change PairSource _ (s.regs.gpr[1] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[1] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, x16, y16, ldpView_of_atState cur ss ok.hRead_16⟩
      apply sourceOfRead ss ok.hRead_16
      change ((b0_g_16 base g sp fl V x1 y1 x16 y16)[1] + 16#64).toNat % 8 = 0
      have hx : (b0_g_16 base g sp fl V x1 y1 x16 y16)[1] = g[1] := by
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_10, b0_g_11, b0_g_12, b0_g_13, b0_g_14, b0_g_15, b0_g_16,
          Forms.Conditional.Csinc.operands, BitVec.reduceToNat,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl]
      omega
  · intro h
    have off : (StrbImmU.offset (leaf.fields k)).toNat < 32 := by
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have ptr : s.regs.gpr[0] = g[0] := by
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [block0State] at ss <;> rw [ss.2.1] <;>
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_10, b0_g_11, b0_g_12, b0_g_13, b0_g_14, b0_g_15, b0_g_16, b0_g_17, b0_g_18, b0_g_19, b0_g_20, b0_g_21, b0_g_22, b0_g_23, b0_g_24, b0_g_25, b0_g_26, b0_g_27, b0_g_28, b0_g_29, b0_g_30, b0_g_31, b0_g_32, b0_g_33, b0_g_35, b0_g_36, b0_g_38, b0_g_39, b0_g_41, b0_g_43, b0_g_45, b0_g_46, b0_g_48, b0_g_50, b0_g_53, b0_g_55, b0_g_57, b0_g_58, b0_g_60, b0_g_62, b0_g_64, b0_g_66, b0_g_68, b0_g_70, b0_g_72, b0_g_74, b0_g_76, b0_g_78, b0_g_80, b0_g_82,
          Forms.Conditional.Csinc.operands, Forms.Conditional.Csel.operands, BitVec.reduceToNat,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
    have wr : WriteOK E a (leaf.va k s) 1 := by
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [block0State] at ss <;> unfold CT0ByteLeaf.Shape.va <;> rw [ss.2.1]
      · exact ok.hWr_33
      · exact ok.hWr_36
      · exact ok.hWr_39
      · exact ok.hWr_41
      · exact ok.hWr_43
      · exact ok.hWr_46
      · exact ok.hWr_48
      · exact ok.hWr_50
      · exact ok.hWr_51
      · exact ok.hWr_53
      · exact ok.hWr_55
      · exact ok.hWr_58
      · exact ok.hWr_60
      · exact ok.hWr_62
      · exact ok.hWr_64
      · exact ok.hWr_66
      · exact ok.hWr_68
      · exact ok.hWr_70
      · exact ok.hWr_72
      · exact ok.hWr_74
      · exact ok.hWr_76
      · exact ok.hWr_78
      · exact ok.hWr_80
      · exact ok.hWr_82
      · exact ok.hWr_83
      · exact ok.hWr_84
      · exact ok.hWr_85
      · exact ok.hWr_86
      · exact ok.hWr_87
      · exact ok.hWr_88
      · exact ok.hWr_89
      · exact ok.hWr_90
    have va : leaf.va k s = g[0] + BitVec.ofNat 64 (StrbImmU.offset (leaf.fields k)).toNat := by
      unfold CT0ByteLeaf.Shape.va
      rw [ptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨⟨⟨wr.access.carry reg.walk, wr.inW⟩, ?_⟩, ?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst j
      rw [va,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
      exact reg.walk.normal (normal _ off)
    · apply CT0Destination.carry reg.walk
      intro j hj
      have : j = 0 := by omega
      subst j
      rw [va,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
      exact d _ off

def cert [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (events : IsaWitness.Release.TwoRun.ScalarStore.WriteEvents) {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) (sec : Nat → Prop) (r0 : Regs) :
    let P := leaf.Entry E (pcAt base) sec r0 (Start E base retPC)
    CT0FnCert [listing] (kernelLLab mask sec (reached P 0))
      (kernelLLab mask sec (reached P CtScToBytes.count)) :=
  leaf.ofViews checked safe ct1_spec events sec r0 E (pcAt base) (Start E base retPC)
    (progress good det code back) (views good det code)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScToBytes
end
