/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ViewR
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRB
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LtbDataExit
/-! D2483. Model witness for the data abort inputs at word zero.
The code fetch succeeds and the right limb is absent. No image binding. -/
open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0)
@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open IsaWitness.Release.Export IsaWitness.Release.Export.SveV1Closed
open Sail ArmFull ArmFull.Functions
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRWitnessC
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbData

private theorem left : LimbR stS 0 limbA 0 0 0 := by
  have h : ∀ i < 32, pageByte (8 + i) = limbByte limbA 0 0 0 i := by decide +kernel
  intro i hi
  dsimp only
  left
  have addr : (0 : BitVec 64) + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) := by
    rw [BitVec.ofNat_add]; rfl
  rw [addr, ← h i hi]
  exact ⟨(@SynCorePage.readByte_F inputs ⟨8 + i, by omega⟩).1,
    @SynCorePage.normalLeaf_F inputs ⟨8 + i, by omega⟩⟩

private theorem right (b0 b1 b2 b3 : BitVec 64) : LimbR stS 0x100000#64 b0 b1 b2 b3 :=
  fun i hi => .inr (LtbDataExit.absent i hi)

private theorem image : CodeR 0x48#64 stS := by
  have h : ∀ j < 35, ∀ i < 4, pageByte (0x48 + 4 * j + i) = cb j i := by decide +kernel
  intro j hj i hi
  dsimp only
  intro _
  rw [show 0x48#64 + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i =
      BitVec.ofNat 64 (0x48 + 4 * j + i) by rw [BitVec.ofNat_add, BitVec.ofNat_add],
    ← h j hj i hi]
  exact (@SynCorePage.readByte_F inputs ⟨0x48 + 4 * j + i, by omega⟩).1

theorem wrong : ¬ LimbR stS 0 0 0 0 0 := by
  intro h
  obtain ⟨r, _⟩ := left.resident 0 (by decide) (by
    exact Option.isSome_of_eq_some (@SynCorePage.readByte_F inputs ⟨8, by decide⟩).1)
  have h' := h.resident 0 (by decide) (by rw [r]; rfl)
  rw [r] at h'
  exact absurd h'.1 (by decide +kernel)

theorem contrast : XViewR 0x48#64 0 0x100000#64 limbA 0 0 0 0 0 0 0 stS ∧
    ¬ XView 0x48#64 0 0x100000#64 limbA 0 0 0 0 0 0 0 stS := by
  unfold XViewR XView
  rw [seeReset_stS]
  refine ⟨⟨image, readDescDisjoint, left, right _ _ _ _, by decide, by decide,
    LtbDataExit.backed, by decide⟩, ?_⟩
  intro h
  have r := (h.2.2.2.1 0 (by decide)).1
  change el0ReadByte? stS 0x100008#64 = some _ at r
  rw [LtbDataExit.missing] at r
  cases r

private theorem miss : ¬ TouchedRes 0 stS := by
  intro h
  have r := h.2 0 (by decide)
  change (el0ReadByte? stS 0x100008#64).isSome at r
  rw [LtbDataExit.missing] at r
  cases r

private theorem mapped : ∀ i < 4, (el0FetchPA? stS (stS.regs._PC + BitVec.ofNat 64 i)).isSome := by
  intro i hi
  obtain ⟨_, _, _, _, f0, f1, f2, f3⟩ := LtbDataArm.codeP
  match i with
  | 0 => simpa using f0
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact f3
  | i + 4 => omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem polled : ExitRB.Polled stS := by
  apply ExitRB.pollCheck_sound
  decide +kernel

theorem joint (real : Type) [SailReal real] [SailReal.Laws real] :
    InvR I0 hI0 (real := real) FormInventory.fullInventory limbA 0 0 0 0 0 0 0
      (track stS.regs.gpr) 0 stS ∧
    XViewR 0x48#64 (track stS.regs.gpr).x0 (track stS.regs.gpr).x1 limbA 0 0 0 0 0 0 0 stS ∧
    stS.regs._PC = 0x48#64 + BitVec.ofNat 64 (4 * 0) ∧
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset stS) ∧
    (track stS.regs.gpr).x0.toNat + 40 ≤ 2 ^ 55 ∧ (track stS.regs.gpr).x1.toNat + 40 ≤ 2 ^ 55 ∧
    HostCfg (seeReset stS) ∧ IsaWitness.Release.Export.CardExitHcr.RouteQuiet (seeReset stS).regs ∧
    (∀ i < 4, (el0FetchPA? stS (stS.regs._PC + BitVec.ofNat 64 i)).isSome) ∧
    ¬ TouchedRes 0 (seeReset stS) ∧
    ∃ t, (__TopLevel (real := real) () : SailM Unit) (seeReset stS) = .ok () t ∧
      t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨c, acc, sF, t, B, cycle, ne⟩ := LtbDataExit.abortRun real
  rw [seeReset_stS]
  refine ⟨?_, contrast.1, by rw [pc]; decide, readDescDisjoint, by decide +kernel,
    by decide +kernel, ⟨@SynCore.regime inputs, LtbDataExit.host.2, @SynCore.irq inputs⟩,
    .inl LtbDataExit.host.2, mapped, miss, t, cycle, ne⟩
  refine ⟨rfl, ⟨c, acc, ?_, B.hcs, B.hWR, B.hRS, ?_, ?_, B.hRT, B.hK, B.hP, ?_, ?_, ?_, ?_⟩,
    fun r => False.elim (miss (by rwa [seeReset_stS] at r))⟩
  · rw [IsaWitness.Release.Export.SvebM1b.canon_eq_full]; exact B.H
  · intro w s h
    rw [B.hfetch] at h
    cases h
    rfl
  · rw [seeReset_stS]; exact el
  · rw [seeReset_stS, pc]; decide
  · rw [seeReset_stS]; exact btypeNext
  · rw [seeReset_stS]
    intro d hd
    obtain ⟨c', _, _, h, lt⟩ := cfg0
    rw [h.cfg] at hd
    cases hd
    exact lt
  · rw [seeReset_stS]; exact btype

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRWitnessC
