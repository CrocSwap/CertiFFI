/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Frames
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroCert
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmovDecode

/-! Memory views at the four loads and two stores of the scalar conditional move. -/

open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmov
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (WalkBaseM)
open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtScCmovBlocks
open CT0ScIsZero (Setup extraFor AuthorityFor PairSource ImageAt physicalOfImageAt authorityFor_cursor same_run sourceOfRead unsnoc)
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
set_option autoImplicit false


attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Frames
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open IsaWitness.Std.UserView
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000


open IsaWitness.Forms.Impl.Forms.LoadStore

def storeFields (k : Nat) : StpOffset.Fields :=
  match CtScCmov.operands k with
  | .stp x => x
  | _ => ⟨0, 0, 0, 0, 0⟩

theorem prefixFacts {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base)
    {k : Nat} (hk : k < CtScCmov.count) {a s : State}
    (start : Start E base retPC a)
    (al : a.regs.gpr[0].toNat % 8 = 0)
    (al1 : a.regs.gpr[1].toNat % 8 = 0)
    (run : RunG (UserCycle Rat fullInventory) k a s) :
    Region.Run E k a s ∧ Cursor E.code s (pcAt base k) (CtScCmov.words k) ∧
    (load k → PairSource (seeReset s) (ldpVA (fields k) (seeReset s).regs) ∧
      ∃ lo hi, LineCert.LdpView (ldpVA (fields k) (seeReset s).regs) lo hi (seeReset s)) ∧
    (store k → WriteNormalOK E s (pairVa (storeFields k) s) 16 ∧
      Mem.Store.isAligned (pairVa (storeFields k) s) 8 = true ∧
      StoreAccess a (pairVa (storeFields k) s) 16 ∧
      pairVa (storeFields k) s = a.regs.gpr[0] + (if k = 13 then 0#64 else 16#64)) := by
  change k < 22 at hk
  obtain ⟨ha, g, sp, fl, V, a0, a1, b0, b1, c0, c1, d0, d1, st, ok, _⟩ := start
  rw [st.2.1] at al al1
  have facts : Region.Run E k a s ∧ At E (pcAt base k) s ∧
      block0State a base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1 k s := by
    by_cases z : k = 0
    · subst k
      cases run
      exact ⟨Region.Run.refl _ _, ha, st⟩
    obtain ⟨u, r, reg, hat, hst⟩ := block0Prefix E good det a base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1
      code ok k (by omega) (by omega) a ha st
    cases same_run run r
    rw [Nat.zero_add] at hat
    exact ⟨reg, hat, hst⟩
  obtain ⟨reg, ⟨_, w, hw, cur⟩, ss⟩ := facts
  rw [det _ _ _ hw (code k hk)] at cur
  refine ⟨reg, cur, ?_, ?_⟩
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · change atState a g sp fl V s at ss
      change PairSource _ (s.regs.gpr[1] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[1] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, a0, a1, ldpView_of_atState cur ss ok.hRead_0⟩
      apply sourceOfRead ss ok.hRead_0
      change (g[1] + 0#64).toNat % 8 = 0
      simpa using al1
    · change atState a (b0_g_2 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1) sp fl V s at ss
      change PairSource _ (s.regs.gpr[0] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[0] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, b0, b1, ldpView_of_atState cur ss ok.hRead_2⟩
      apply sourceOfRead ss ok.hRead_2
      change ((b0_g_2 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1)[0] + 0#64).toNat % 8 = 0
      have hx : (b0_g_2 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1)[0] = g[0] := by
        simp only [b0_g_1, b0_g_2,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      simpa using al
    · change atState a (b0_g_5 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1) sp fl V s at ss
      change PairSource _ (s.regs.gpr[0] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[0] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, c0, c1, ldpView_of_atState cur ss ok.hRead_5⟩
      apply sourceOfRead ss ok.hRead_5
      change ((b0_g_5 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1)[0] + 16#64).toNat % 8 = 0
      have hx : (b0_g_5 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1)[0] = g[0] := by
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl]
      omega
    · change atState a (b0_g_11 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1) sp fl V s at ss
      change PairSource _ (s.regs.gpr[1] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[1] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, d0, d1, ldpView_of_atState cur ss ok.hRead_11⟩
      apply sourceOfRead ss ok.hRead_11
      change ((b0_g_11 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1)[1] + 16#64).toNat % 8 = 0
      have hx : (b0_g_11 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1)[1] = g[1] := by
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_10, b0_g_11,
          IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands, IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, BitVec.reduceToNat, Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl]
      omega

  · have carry : ∀ b, WriteNormalOK E a b 16 → WriteNormalOK E s b 16 := by
      intro b h
      exact ⟨⟨h.access.carry reg.walk, h.inW⟩, fun i hi => reg.walk.normal (h.normal i hi)⟩
    intro h
    rcases h with rfl | rfl
    · change atState a (b0_g_13 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1) sp fl V s at ss
      unfold pairVa
      rw [baseVal_of_atState ss]
      refine ⟨carry _ ok.hWr_13, ok.hAl_13, ok.hWr_13.access, ?_⟩
      rw [st.2.1]
      change (b0_g_13 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1)[0] + 0#64 = g[0] + 0#64
      simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_10, b0_g_11, b0_g_12, b0_g_13,
        IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands, IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands,
        BitVec.reduceToNat, Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
    · change atState a (b0_g_20 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1) sp fl (b0_V_14 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1) s at ss
      unfold pairVa
      rw [baseVal_of_atState ss]
      refine ⟨carry _ ok.hWr_20, ok.hAl_20, ok.hWr_20.access, ?_⟩
      rw [st.2.1]
      change (b0_g_20 base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1)[0] + 16#64 = g[0] + 16#64
      simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_10, b0_g_11, b0_g_12, b0_g_13, b0_g_15, b0_g_16, b0_g_17, b0_g_18, b0_g_19, b0_g_20,
        IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands, IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands,
        BitVec.reduceToNat, Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmov
end
