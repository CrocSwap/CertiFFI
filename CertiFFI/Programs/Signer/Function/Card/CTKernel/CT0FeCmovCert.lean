/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeCmovChecks
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeCmovBlocks


/-! Execution and memory views for the FeCmov leaf. -/
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeCmov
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




open CtFeCmov CT0MixedLeaf
open CtFeCmovBlocks
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)

def Start (E : Env) (base retPC : BitVec 64) (a : State) : Prop :=
  At E (pcAt base 0) a ∧
  a.regs.gpr[0].toNat % 8 = 0 ∧ a.regs.gpr[1].toNat % 8 = 0 ∧
  a.regs.gpr[1].toNat + 40 ≤ 2 ^ 55 ∧
  ∃ g sp fl V x0 y0 d2 d10 x13 y13 d15 d21,
    atState a g sp fl V a ∧ Block0Ok E a base g sp fl V x0 y0 d2 d10 x13 y13 d15 d21 ∧
    (block0_out base g sp fl V x0 y0 d2 d10 x13 y13 d15 d21).g[30] = retPC

theorem progress {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) :
    ∀ k, k < CtFeCmov.count → ∀ s, reached (Start E base retPC) k s →
      ∃ t, UserCycle Rat fullInventory s t := by
  apply reached_progress
  intro a h
  obtain ⟨ha, _, _, _, g, sp, fl, V, x0, y0, d2, d10, x13, y13, d15, d21, st, ok, lr⟩ := h
  have body := block0Timed E good det a base g sp fl V x0 y0 d2 d10 x13 y13 d15 d21 code ok
  obtain ⟨t, run, _⟩ := CT0TimedLeaf.returnRun good det body
    (code 25 (by decide)) back lr ha st
  exact ⟨t, run⟩

theorem views {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base) {sec : Nat → Prop}
    (k : Nat) (hk : k < CtFeCmov.count) (a s : State) (start : Start E base retPC a)
    (normal : ∀ i < 32, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset a) (a.regs.gpr[0] + BitVec.ofNat 64 i))
    (d : Destination (fun p => ¬ sec p) (seeReset a) a.regs.gpr[0] 32)
    (run : RunG (UserCycle Rat fullInventory) k a s) :
    Region.Run E k a s ∧ Cursor E.code s (pcAt base k) (CtFeCmov.words k) ∧ leaf.Views E sec k s := by
  change k < 26 at hk
  obtain ⟨ha, al0, al1, low, g, sp, fl, V, x0, y0, d2, d10, x13, y13, d15, d21, st, ok, _⟩ := start
  rw [st.2.1] at d normal al0 al1 low
  have facts : Region.Run E k a s ∧ At E (pcAt base k) s ∧
      block0State a base g sp fl V x0 y0 d2 d10 x13 y13 d15 d21 k s := by
    by_cases z : k = 0
    · subst k
      cases run
      exact ⟨Region.Run.refl _ _, ha, st⟩
    obtain ⟨u, r, reg, hat, hst⟩ := block0Prefix E good det a base g sp fl V x0 y0 d2 d10 x13 y13 d15 d21
      code ok k (by omega) (by omega) a ha st
    cases same_run run r
    rw [Nat.zero_add] at hat
    exact ⟨reg, hat, hst⟩
  obtain ⟨reg, ⟨_, w, hw, cur⟩, ss⟩ := facts
  rw [det _ _ _ hw (code k hk)] at cur
  refine ⟨reg, cur, ?_, ?_, ?_⟩
  · intro h
    rcases h with rfl | rfl
    · simp only [block0State] at ss
      change PairSource _ (s.regs.gpr[0] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[0] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, x0, y0, ldpView_of_atState cur ss ok.hRead_0⟩
      apply sourceOfRead ss ok.hRead_0
      change (g[0] + 0#64).toNat % 8 = 0
      simpa using al0
    · simp only [block0State] at ss
      change PairSource _ (s.regs.gpr[0] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[0] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, x13, y13, ldpView_of_atState cur ss ok.hRead_13⟩
      apply sourceOfRead ss ok.hRead_13
      change ((b0_g_13 base g sp fl V x0 y0 d2 d10 x13 y13 d15 d21)[0] + 16#64).toNat % 8 = 0
      simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_11, b0_g_12, b0_g_13, Forms.LogicalShift.And.operands, Forms.LogicalShift.Orr.operands, BitVec.reduceToNat, Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl]
      omega
  · intro h
    have ptr : s.regs.gpr[1] = g[1] := by
      rcases h with rfl|rfl|rfl|rfl <;> simp only [block0State] at ss <;> rw [ss.2.1] <;>
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_11, b0_g_12, b0_g_13, b0_g_14, b0_g_16, b0_g_17, b0_g_18, b0_g_19, b0_g_20, Forms.LogicalShift.And.operands, Forms.LogicalShift.Orr.operands, BitVec.reduceToNat, Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
    have off : (LdrImmU.offset (leaf.src k)).toNat ≤ 24 ∧
        (LdrImmU.offset (leaf.src k)).toNat % 8 = 0 := by
      rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
    refine ⟨?_,?_,?_⟩
    · unfold CT0MixedLeaf.Shape.ra
      rw [ptr,BitVec.toNat_add]
      omega
    · unfold CT0MixedLeaf.Shape.ra
      rw [ptr,BitVec.toNat_add]
      omega
    rcases h with rfl|rfl|rfl|rfl <;> simp only [block0State] at ss <;>
      unfold CT0MixedLeaf.Shape.ra <;> rw [ss.2.1]
    · refine ⟨?_,fun j hj => ss.1.normal (ok.hRead_2.normal j hj)⟩
      intro j hj
      exact (bytes_of_readOK ss ok.hRead_2 j hj).symm ▸ rfl
    · refine ⟨?_,fun j hj => ss.1.normal (ok.hRead_10.normal j hj)⟩
      intro j hj
      exact (bytes_of_readOK ss ok.hRead_10 j hj).symm ▸ rfl
    · refine ⟨?_,fun j hj => ss.1.normal (ok.hRead_15.normal j hj)⟩
      intro j hj
      exact (bytes_of_readOK ss ok.hRead_15 j hj).symm ▸ rfl
    · refine ⟨?_,fun j hj => ss.1.normal (ok.hRead_21.normal j hj)⟩
      intro j hj
      exact (bytes_of_readOK ss ok.hRead_21 j hj).symm ▸ rfl
  · intro h
    have off : (StrImmU.offset (leaf.fields k)).toNat ≤ 24 := by
      rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
    have ptr : s.regs.gpr[0] = g[0] := by
      rcases h with rfl|rfl|rfl|rfl <;> simp only [block0State] at ss <;> rw [ss.2.1] <;>
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_11, b0_g_12, b0_g_13, b0_g_14, b0_g_16, b0_g_17, b0_g_18, b0_g_19, b0_g_20, b0_g_22, b0_g_23, b0_g_24, Forms.LogicalShift.And.operands, Forms.LogicalShift.Orr.operands, BitVec.reduceToNat, Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
    have wr : Mem.Store.isAligned (leaf.va k s) 8 = true ∧ WriteOK E a (leaf.va k s) 8 := by
      rcases h with rfl|rfl|rfl|rfl <;> simp only [block0State] at ss <;>
        unfold CT0MixedLeaf.Shape.va <;> rw [ss.2.1]
      · exact ⟨ok.hAl_9,ok.hWr_9⟩
      · exact ⟨ok.hAl_14,ok.hWr_14⟩
      · exact ⟨ok.hAl_20,ok.hWr_20⟩
      · exact ⟨ok.hAl_24,ok.hWr_24⟩
    have va (i : Nat) : leaf.va k s + BitVec.ofNat 64 i =
        g[0] + BitVec.ofNat 64 ((StrImmU.offset (leaf.fields k)).toNat + i) := by
      unfold CT0MixedLeaf.Shape.va
      rw [ptr, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
    refine ⟨wr.1,⟨⟨wr.2.access.carry reg.walk, wr.2.inW⟩, ?_⟩, ?_⟩
    · intro j hj
      rw [va]
      exact reg.walk.normal (normal _ (by omega))
    · apply CT0Destination.carry reg.walk
      intro j hj
      rw [va]
      exact d _ (by omega)

def cert [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (events : IsaWitness.Release.TwoRun.ScalarStore.WriteEvents)
    (reads : IsaWitness.Release.TwoRun.ScalarLoad.ReadEvents) {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) (sec : Nat → Prop) (r0 : Regs) :
    let P := leaf.Entry E (pcAt base) sec r0 (Start E base retPC)
    CT0FnCert [listing] (kernelLLab mask sec (reached P 0))
      (kernelLLab mask sec (reached P CtFeCmov.count)) :=
  leaf.ofViews checked safe ct1_spec events reads sec r0 E (pcAt base) (Start E base retPC)
    (progress good det code back) (views good det code)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeCmov
end
