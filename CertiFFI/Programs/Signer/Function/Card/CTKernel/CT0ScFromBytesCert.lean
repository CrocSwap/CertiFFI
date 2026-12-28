/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0NormalPair
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScFromBytesChecks
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScFromBytesBlocks


/-! Execution and memory views for the ScFromBytes (leaf out). -/
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
open IsaWitness.Release.TwoRun.StpWord (WriteEvents)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScFromBytes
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
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config




open CtScFromBytes CT0PairLeaf
open CtScFromBytesBlocks
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)

variable (out : BitVec 64)

def StartFor (aligned : Bool) (E : Env) (base retPC : BitVec 64) (a : State) : Prop :=
  At E (pcAt base 0) a ∧
  (if aligned then a.regs.gpr[1].toNat % 8 = 0 else True) ∧
  a.regs.gpr[0] = out ∧
  ∃ g sp fl V x1 y1 x18 y18,
    atState a g sp fl V a ∧ Block0Ok E a base g sp fl V x1 y1 x18 y18 ∧
    (block0_out base g sp fl V x1 y1 x18 y18).g[30] = retPC

/-- This specialization requires an eight-byte-aligned input for both pair loads.
The signature imports at verify_key words 19 and 28 receive inner SP + 5 and SP + 37.
Both use the separate normal-read interface below. -/
abbrev Start := StartFor out true

/-- Only the original executable block and its normal-memory views are required. -/
abbrev NormalStart := StartFor out false

def Source (aligned : Bool) (s : State) (va : BitVec 64) : Prop :=
  if aligned then PairSource s va else True

theorem progressFor (aligned : Bool) {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) :
    ∀ k, k < CtScFromBytes.count → ∀ s, reached (StartFor out aligned E base retPC) k s →
      ∃ t, UserCycle Rat fullInventory s t := by
  apply reached_progress
  intro a h
  obtain ⟨ha, _, _, g, sp, fl, V, x1, y1, x18, y18, st, ok, lr⟩ := h
  have body := block0Timed E good det a base g sp fl V x1 y1 x18 y18 code ok
  obtain ⟨t, run, _⟩ := CT0TimedLeaf.returnRun good det body
    (code 40 (by decide)) back lr ha st
  exact ⟨t, run⟩

theorem viewsFor (aligned : Bool) {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base) {sec : Nat → Prop}
    (k : Nat) (hk : k < CtScFromBytes.count) (a s : State) (start : StartFor out aligned E base retPC a)
    (d : Destination (fun p => ¬ sec p) (seeReset a) a.regs.gpr[0] 32)
    (run : RunG (UserCycle Rat fullInventory) k a s) :
    Region.Run E k a s ∧ Cursor E.code s (pcAt base k) (CtScFromBytes.words k) ∧ (leaf out).ViewsWith (Source aligned) E sec k s := by
  change k < 41 at hk
  obtain ⟨ha, al1, hout, g, sp, fl, V, x1, y1, x18, y18, st, ok, _⟩ := start
  rw [st.2.1] at d al1 hout
  have facts : Region.Run E k a s ∧ At E (pcAt base k) s ∧
      block0State a base g sp fl V x1 y1 x18 y18 k s := by
    by_cases z : k = 0
    · subst k
      cases run
      exact ⟨Region.Run.refl _ _, ha, st⟩
    obtain ⟨u, r, reg, hat, hst⟩ := block0Prefix E good det a base g sp fl V x1 y1 x18 y18
      code ok k (by omega) (by omega) a ha st
    cases same_run run r
    rw [Nat.zero_add] at hat
    exact ⟨reg, hat, hst⟩
  obtain ⟨reg, ⟨_, w, hw, cur⟩, ss⟩ := facts
  rw [det _ _ _ hw (code k hk)] at cur
  refine ⟨reg, cur, ?_, ?_⟩
  · intro h
    rcases h with rfl | rfl
    · change atState a (b0_g_1 base g sp fl V x1 y1 x18 y18) sp _ V s at ss
      change Source aligned _ (s.regs.gpr[1] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[1] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, x1, y1, ldpView_of_atState cur ss ok.hRead_1⟩
      cases aligned
      · exact trivial
      change g[1].toNat % 8 = 0 at al1
      apply sourceOfRead ss ok.hRead_1
      change ((b0_g_1 base g sp fl V x1 y1 x18 y18)[1] + 16#64).toNat % 8 = 0
      have hx : (b0_g_1 base g sp fl V x1 y1 x18 y18)[1] = g[1] := by
        simp only [b0_g_1,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl]
      omega
    · change atState a (b0_g_18 base g sp fl V x1 y1 x18 y18) sp _ V s at ss
      change Source aligned _ (s.regs.gpr[1] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[1] + _) x y _
      rw [ss.2.1]
      refine ⟨?_, x18, y18, ldpView_of_atState cur ss ok.hRead_18⟩
      cases aligned
      · exact trivial
      change g[1].toNat % 8 = 0 at al1
      apply sourceOfRead ss ok.hRead_18
      change ((b0_g_18 base g sp fl V x1 y1 x18 y18)[1] + 0#64).toNat % 8 = 0
      have hx : (b0_g_18 base g sp fl V x1 y1 x18 y18)[1] = g[1] := by
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_10, b0_g_11, b0_g_12, b0_g_13, b0_g_14, b0_g_15, b0_g_16, b0_g_17, b0_g_18,
          Forms.LogicalShift.Orr.operands, Forms.Conditional.Csinc.operands, BitVec.reduceToNat,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      rw [hx]
      simpa using al1
  · have carry : ∀ b, WriteNormalOK E a b 16 → WriteNormalOK E s b 16 := by
      intro b h
      exact ⟨⟨h.access.carry reg.walk, h.inW⟩, fun i hi => reg.walk.normal (h.normal i hi)⟩
    intro h
    rcases h with rfl | rfl
    · change atState a (b0_g_35 base g sp fl V x1 y1 x18 y18) sp _ _ s at ss
      unfold pairVa
      rw [baseVal_of_atState ss]
      have hx : (b0_g_35 base g sp fl V x1 y1 x18 y18)[0] = g[0] := by
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_10, b0_g_11, b0_g_12, b0_g_13, b0_g_14, b0_g_15, b0_g_16, b0_g_17, b0_g_18, b0_g_19, b0_g_20, b0_g_21, b0_g_22, b0_g_23, b0_g_24, b0_g_25, b0_g_26, b0_g_27, b0_g_28, b0_g_29, b0_g_30, b0_g_31, b0_g_32, b0_g_33, b0_g_34, b0_g_35,
          Forms.LogicalShift.Orr.operands, Forms.Conditional.Csinc.operands, Forms.Conditional.Csel.operands, BitVec.reduceToNat,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨carry _ ok.hWr_35, ok.hAl_35, ?_, ?_⟩
      · apply CT0Destination.carry reg.walk
        change Destination _ _ ((b0_g_35 base g sp fl V x1 y1 x18 y18)[0] + 0#64) 16
        rw [hx]
        intro i hi
        rw [BitVec.add_zero]
        exact d i (by omega)
      · intro va h
        change some (out + 0#64) = some va at h
        change (b0_g_35 base g sp fl V x1 y1 x18 y18)[0] + 0#64 = va
        rw [hx,hout]
        exact Option.some.inj h
    · change atState a (b0_g_39 base g sp fl V x1 y1 x18 y18) sp _ _ s at ss
      unfold pairVa
      rw [baseVal_of_atState ss]
      have hx : (b0_g_39 base g sp fl V x1 y1 x18 y18)[8] = g[0] := by
        simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_10, b0_g_11, b0_g_12, b0_g_13, b0_g_14, b0_g_15, b0_g_16, b0_g_17, b0_g_18, b0_g_19, b0_g_20, b0_g_21, b0_g_22, b0_g_23, b0_g_24, b0_g_25, b0_g_26, b0_g_27, b0_g_28, b0_g_29, b0_g_30, b0_g_31, b0_g_32, b0_g_33, b0_g_34, b0_g_35, b0_g_37, b0_g_38, b0_g_39,
          Forms.LogicalShift.Orr.operands, Forms.Conditional.Csinc.operands, Forms.Conditional.Csel.operands, BitVec.reduceToNat,
          Vector.getElem_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte]
        change (0#64 ||| ((b0_g_4 base g sp fl V x1 y1 x18 y18)[0] <<< (0 : Nat))) = g[0]
        simp [b0_g_4,b0_g_3,b0_g_2,b0_g_1]
      refine ⟨carry _ ok.hWr_39, ok.hAl_39, ?_, ?_⟩
      · apply CT0Destination.carry reg.walk
        change Destination _ _ ((b0_g_39 base g sp fl V x1 y1 x18 y18)[8] + 16#64) 16
        rw [hx]
        intro i hi
        rw [BitVec.add_assoc, show 16#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (16 + i) by
          rw [BitVec.ofNat_add]]
        exact d (16 + i) (by omega)
      · intro va h
        change some (out + 16#64) = some va at h
        change (b0_g_39 base g sp fl V x1 y1 x18 y18)[8] + 16#64 = va
        rw [hx,hout]
        exact Option.some.inj h

theorem progress {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) :
    ∀ k, k < CtScFromBytes.count → ∀ s, reached (Start out E base retPC) k s →
      ∃ t, UserCycle Rat fullInventory s t :=
  progressFor out true good det code back

theorem views {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base) {sec : Nat → Prop}
    (k : Nat) (hk : k < CtScFromBytes.count) (a s : State) (start : Start out E base retPC a)
    (d : Destination (fun p => ¬ sec p) (seeReset a) a.regs.gpr[0] 32)
    (run : RunG (UserCycle Rat fullInventory) k a s) :
    Region.Run E k a s ∧ Cursor E.code s (pcAt base k) (CtScFromBytes.words k) ∧ (leaf out).Views E sec k s :=
  viewsFor out true good det code k hk a s start d run

def cert [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (events : WriteEvents) {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) (sec : Nat → Prop) (r0 : Regs) :
    let P := (leaf out).Entry E (pcAt base) sec r0 (Start out E base retPC)
    CT0FnCert [listing] (kernelLLab mask sec (reached P 0))
      (kernelLLab mask sec (reached P CtScFromBytes.count)) :=
  (leaf out).ofViews (checked out) (safe out) ct1_spec events sec r0 E (pcAt base) (Start out E base retPC)
    (progress out good det code back) (views out good det code)

/-- All 41 cycles, including RET, with no alignment condition on x1. -/
def normalCert [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (reads : CertiFFI.Card.Rules.Release.TwoRun.LdpExact.NormalEvents)
    (events : WriteEvents) {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) (sec : Nat → Prop) (r0 : Regs) :
    let P := (leaf out).Entry E (pcAt base) sec r0 (NormalStart out E base retPC)
    CT0FnCert [listing] (kernelLLab mask sec (reached P 0))
      (kernelLLab mask sec (reached P CtScFromBytes.count)) :=
  (leaf out).ofNormal (checked out) (safe out) ct1_spec reads events sec r0 E (pcAt base) (NormalStart out E base retPC)
    (progressFor out false good det code back) (viewsFor out false good det code) _ (fun _ h => h)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScFromBytes
end
