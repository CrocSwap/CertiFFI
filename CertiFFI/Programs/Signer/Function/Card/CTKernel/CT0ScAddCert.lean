/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScAddChecks
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScAddBlocks


/-! Execution and memory views for the ScAdd leaf. -/
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
open IsaWitness.Release.TwoRun.StpWord (WriteEvents)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScAdd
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
open CertiFFI.Card.Rules.Release.TwoRun.StpWord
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




open CtScAdd CT0PairLeaf
open CtScAddBlocks
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)

def Start (E : Env) (base retPC : BitVec 64) (a : State) : Prop :=
  At E (pcAt base 0) a ∧
  a.regs.gpr[2].toNat % 8 = 0 ∧
  a.regs.gpr[1].toNat % 8 = 0 ∧
  ∃ g sp fl V x0 y0 x2 y2 x4 y4 x9 y9,
    atState a g sp fl V a ∧ Block0Ok E a base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9 ∧
    (block0_out base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9).g[30] = retPC

theorem progress {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) :
    ∀ k, k < CtScAdd.count → ∀ s, reached (Start E base retPC) k s →
      ∃ t, UserCycle Rat fullInventory s t := by
  apply reached_progress
  intro a h
  obtain ⟨ha, _, _, g, sp, fl, V, x0, y0, x2, y2, x4, y4, x9, y9, st, ok, lr⟩ := h
  have body := block0Timed E good det a base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9 code ok
  obtain ⟨t, run, _⟩ := CT0TimedLeaf.returnRun good det body
    (code 54 (by decide)) back lr ha st
  exact ⟨t, run⟩

theorem views {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base) {sec : Nat → Prop}
    (k : Nat) (hk : k < CtScAdd.count) (a s : State) (start : Start E base retPC a)
    (d : Destination (fun p => ¬ sec p) (seeReset a) a.regs.gpr[0] 32)
    (run : RunG (UserCycle Rat fullInventory) k a s) :
    Region.Run E k a s ∧ Cursor E.code s (pcAt base k) (CtScAdd.words k) ∧ leaf.Views E sec k s := by
  change k < 55 at hk
  obtain ⟨ha, al2, al1, g, sp, fl, V, x0, y0, x2, y2, x4, y4, x9, y9, st, ok, _⟩ := start
  rw [st.2.1] at d al2 al1
  have facts : Region.Run E k a s ∧ At E (pcAt base k) s ∧
      block0State a base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9 k s := by
    by_cases z : k = 0
    · subst k
      cases run
      exact ⟨Region.Run.refl _ _, ha, st⟩
    obtain ⟨u, r, reg, hat, hst⟩ := block0Prefix E good det a base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9
      code ok k (by omega) (by omega) a ha st
    cases same_run run r
    rw [Nat.zero_add] at hat
    exact ⟨reg, hat, hst⟩
  obtain ⟨reg, ⟨_, w, hw, cur⟩, ss⟩ := facts
  rw [det _ _ _ hw (code k hk)] at cur
  refine ⟨reg, cur, ?_, ?_⟩
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · change atState a g sp _ V s at ss
      change PairSource _ (s.regs.gpr[2] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[2] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, x0, y0, ldpView_of_atState cur ss ok.hRead_0⟩
      apply sourceOfRead ss ok.hRead_0
      change (g[2] + 0#64).toNat % 8 = 0
      simpa using al2
    · change atState a (b0_g_2 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9) sp _ V s at ss
      change PairSource _ (s.regs.gpr[1] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[1] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, x2, y2, ldpView_of_atState cur ss ok.hRead_2⟩
      apply sourceOfRead ss ok.hRead_2
      change ((b0_g_2 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9)[1] + 0#64).toNat % 8 = 0
      have hx : (b0_g_2 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9)[1] = g[1] := by
        simp only [b0_g_1, b0_g_2,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      simpa using al1
    · change atState a (b0_g_4 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9) sp _ V s at ss
      change PairSource _ (s.regs.gpr[2] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[2] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, x4, y4, ldpView_of_atState cur ss ok.hRead_4⟩
      apply sourceOfRead ss ok.hRead_4
      change ((b0_g_4 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9)[2] + 16#64).toNat % 8 = 0
      have hx : (b0_g_4 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9)[2] = g[2] := by
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl]
      omega
    · change atState a (b0_g_9 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9) sp _ V s at ss
      change PairSource _ (s.regs.gpr[1] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[1] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, x9, y9, ldpView_of_atState cur ss ok.hRead_9⟩
      apply sourceOfRead ss ok.hRead_9
      change ((b0_g_9 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9)[1] + 16#64).toNat % 8 = 0
      have hx : (b0_g_9 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9)[1] = g[1] := by
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl]
      omega
  · have carry : ∀ b, WriteNormalOK E a b 16 → WriteNormalOK E s b 16 := by
      intro b h
      exact ⟨⟨h.access.carry reg.walk, h.inW⟩, fun i hi => reg.walk.normal (h.normal i hi)⟩
    intro h
    rcases h with rfl | rfl
    · change atState a (b0_g_50 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9) sp _ _ s at ss
      unfold pairVa
      rw [baseVal_of_atState ss]
      refine ⟨carry _ ok.hWr_50, ok.hAl_50, ?_, by intro va h; cases h⟩
      apply CT0Destination.carry reg.walk
      change Destination _ _ ((b0_g_50 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9)[0] + 0#64) 16
      have hx : (b0_g_50 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9)[0] = g[0] := by
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_10, b0_g_11, b0_g_12, b0_g_13, b0_g_14, b0_g_15, b0_g_16, b0_g_17, b0_g_18, b0_g_19, b0_g_20, b0_g_21, b0_g_22, b0_g_23, b0_g_24, b0_g_25, b0_g_26, b0_g_27, b0_g_28, b0_g_29, b0_g_30, b0_g_31, b0_g_32, b0_g_33, b0_g_34, b0_g_35, b0_g_36, b0_g_37, b0_g_38, b0_g_39, b0_g_40, b0_g_41, b0_g_42, b0_g_43, b0_g_44, b0_g_45, b0_g_46, b0_g_47, b0_g_48, b0_g_49, b0_g_50,
          Forms.LogicalShift.And.operands, Forms.Conditional.Csinc.operands, Forms.Conditional.Csel.operands, BitVec.reduceToNat,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      intro i hi
      rw [BitVec.add_zero]
      exact d i (by omega)
    · change atState a (b0_g_53 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9) sp _ _ s at ss
      unfold pairVa
      rw [baseVal_of_atState ss]
      refine ⟨carry _ ok.hWr_53, ok.hAl_53, ?_, by intro va h; cases h⟩
      apply CT0Destination.carry reg.walk
      change Destination _ _ ((b0_g_53 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9)[0] + 16#64) 16
      have hx : (b0_g_53 base g sp fl V x0 y0 x2 y2 x4 y4 x9 y9)[0] = g[0] := by
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_10, b0_g_11, b0_g_12, b0_g_13, b0_g_14, b0_g_15, b0_g_16, b0_g_17, b0_g_18, b0_g_19, b0_g_20, b0_g_21, b0_g_22, b0_g_23, b0_g_24, b0_g_25, b0_g_26, b0_g_27, b0_g_28, b0_g_29, b0_g_30, b0_g_31, b0_g_32, b0_g_33, b0_g_34, b0_g_35, b0_g_36, b0_g_37, b0_g_38, b0_g_39, b0_g_40, b0_g_41, b0_g_42, b0_g_43, b0_g_44, b0_g_45, b0_g_46, b0_g_47, b0_g_48, b0_g_49, b0_g_50, b0_g_52, b0_g_53,
          Forms.LogicalShift.And.operands, Forms.Conditional.Csinc.operands, Forms.Conditional.Csel.operands, BitVec.reduceToNat,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      intro i hi
      rw [BitVec.add_assoc, show 16#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (16 + i) by
        rw [BitVec.ofNat_add]]
      exact d (16 + i) (by omega)

def cert [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (events : WriteEvents) {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) (sec : Nat → Prop) (r0 : Regs) :
    let P := leaf.Entry E (pcAt base) sec r0 (Start E base retPC)
    CT0FnCert [listing] (kernelLLab mask sec (reached P 0))
      (kernelLLab mask sec (reached P CtScAdd.count)) :=
  leaf.ofViews checked safe ct1_spec events sec r0 E (pcAt base) (Start E base retPC)
    (progress good det code back) (views good det code)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScAdd
end
