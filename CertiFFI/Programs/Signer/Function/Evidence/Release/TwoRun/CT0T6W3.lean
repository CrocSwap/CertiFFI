/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6Witness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Entry
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0View
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready
public import CertiFFI.Card.Walk.Table

/-!
# `CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3`: the boundary labels of the `N = 1` witness (T6 (3), W3)

The pieces of the `N = 1` instance of `CT0T6.ct0V_of_words` at the card's word 0 that sit at the
boundary: the start label `L0` over the two lessThanBit entry states `stK true` / `stK false`
(the same registers, different secret limb bytes `secK`), and its SEE-reset step into the decode
label `DX := DW pubX pubMemX` with fetch readiness (`hseeX`). The public set `pubX` is the LDP
card's `pubW` with the control reads `ctlReads`; the public memory is off `secK`. Not a CT0 claim.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open Sail ArmFull IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle (seeReset)
open IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK secK)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (WordCore)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6Witness (DW EW JX RX CoreJ wW)
set_option autoImplicit false

/-- W3's public registers: the LDP card's `pubW` and the control reads. -/
noncomputable def pubX : List Loc := CT0LdpCard.pubW ++ CT0T6.ctlReads

/-- W3's public memory: everything off the secret limb bytes. -/
def pubMemX (p : Nat) : Prop := ¬ secK p

/-- The decode label at word 0. -/
noncomputable abbrev DX : SLab := DW pubX pubMemX

/-- The start label: `DX`'s labelling over the two entry states. -/
noncomputable def L0 : SLab := ⟨DX.lab, fun s => ∃ k, s = stK k⟩

/-! ## The decode label's state invariant at both entry states -/

/-- The card's walk-base readiness at `stK k` (both states have the registers `regsK`). -/
theorem jW_stK (k : Bool) : CT0LdpCard.JW (stK k) := by
  have h := CT0LdpCard.ldpWord_card_start.1.1
  have hr : (stK k).regs = (stK true).regs := by
    rw [LtbCt0Witness.regs_stK, LtbCt0Witness.regs_stK]
  refine ⟨CT0LdpCard.stepReady_same_regs hr h.1, ?_⟩
  rw [hr]
  exact h.2

theorem coreJ_stK (k : Bool) : CoreJ (stK k) :=
  ⟨by show featureAt regsK .FEAT_PMUv3_ICNTR = false; decide +kernel,
    by show NonSecureCycle regsK; unfold NonSecureCycle; decide +kernel⟩

theorem see_stK (k : Bool) : Register.SEE.get (stK k).regs = -1 :=
  CT0LdpCard.ldpWord_card_start.2

/-- Word 0's code at `stK k`'s PC (`0x80`). -/
theorem code_stK (k : Bool) : ∃ b0 b1 b2 b3 : BitVec 8,
    CodeFetchView.CodeAtPC (stK k) (stK k).regs._PC b0 b1 b2 b3 ∧
      CodeFetchView.codeWord b0 b1 b2 b3 = wW := by
  have h0 := LtbCt0Witness.codeByte_stK k 0x80 (by decide) (by decide)
  have h1 := LtbCt0Witness.codeByte_stK k 0x81 (by decide) (by decide)
  have h2 := LtbCt0Witness.codeByte_stK k 0x82 (by decide) (by decide)
  have h3 := LtbCt0Witness.codeByte_stK k 0x83 (by decide) (by decide)
  refine ⟨LtbWitness.pageByte 0x80, LtbWitness.pageByte 0x81, LtbWitness.pageByte 0x82,
    LtbWitness.pageByte 0x83, ?_, ?_⟩
  · rw [LtbCt0Witness.regs_stK, LtbCt0Witness.pc]
    exact ⟨h0.1, h1.1, h2.1, h3.1, h0.2, h1.2, h2.2, h3.2⟩
  · unfold wW; decide +kernel

/-- **Word 0's core facts at `stK k`.** -/
theorem wordCore_stK (k : Bool) : WordCore wW (stK k) := by
  obtain ⟨-, -, -, -, hoff, huser, hnmi, hq, htme, hbtt, hed, -, hbt, -⟩ :=
    LtbCt0Witness.scope_stK k
  exact ⟨code_stK k, hoff, huser, hnmi, hq, htme, hbtt, hed, (coreJ_stK k).1,
    by show regsK.__emulator_termination_opcode = none; decide +kernel, (coreJ_stK k).2, hbt,
    LtbCt0Witness.readDescDisjoint_stK k⟩

/-- **`DX`'s state invariant at `stK k`.** -/
theorem dsinv_stK (k : Bool) : DX.sinv (stK k) :=
  ⟨⟨⟨jW_stK k, coreJ_stK k⟩, CT0LdpCard.ldpReadFacts_stK k⟩, see_stK k, wordCore_stK k⟩

/-! ## `hsee` -/

/-- The two entry states are `DX`-low (same registers and draws, memory off `secK`). -/
theorem low_stK (k k' : Bool) : Low DX.lab (stK k) (stK k') :=
  ⟨IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ regsK, LtbCt0Witness.stK_choice k k', LtbCt0Witness.stK_occ k k',
    fun pa h => LtbCt0Witness.mem_stK_low k k' pa h,
    CT0T6Witness.hDinvW _ (LtbCt0Witness.scope_stK k).2.2.2.2.2.2.2.2.2.2.2.2.1,
    CT0T6Witness.hDinvW _ (LtbCt0Witness.scope_stK k').2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem fetchReady_stK (k : Bool) : FetchReady DX.lab.pubMem (stK k) :=
  LtbCt0Witness.fetchReady_stK k _ (fun p h => by
    show ¬ secK p
    unfold secK
    omega)

/-- **W3 `hsee`.** -/
theorem hseeX (s s' : State) (h : SLow L0 s s') :
    SLow DX (seeReset s) (seeReset s') ∧ FetchReady DX.lab.pubMem (seeReset s) ∧
      FetchReady DX.lab.pubMem (seeReset s') := by
  obtain ⟨-, ⟨k, rfl⟩, ⟨k', rfl⟩⟩ := h
  rw [LtbCt0Witness.seeReset_stK, LtbCt0Witness.seeReset_stK]
  exact ⟨⟨low_stK k k', dsinv_stK k, dsinv_stK k'⟩, fetchReady_stK k, fetchReady_stK k'⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3
