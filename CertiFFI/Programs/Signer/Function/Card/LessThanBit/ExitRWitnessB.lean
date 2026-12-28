/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ViewR
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRB
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LtbFaultExit
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultVhe
/-! D2483. Model witness for the fetch abort inputs at word zero.
The PC points into the missing page. No image binding. -/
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
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRWitnessB
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2fKit

private theorem backed (base : BitVec 64) : FetchBacked base stF := by
  intro j _ c hc
  rw [cfgAt_stF] at hc
  rw [memOf_stF, mem_stF]
  exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.readsBacked _ _ hc _

private theorem zeroLimb (i : Nat) (hi : i < 32) :
    el0ReadByte? stF (0#64 + 8 + BitVec.ofNat 64 i) = some (limbByte 0 0 0 0 i) ∧
      ReadReadyView.NormalLeaf stF (0#64 + 8 + BitVec.ofNat 64 i) := by
  have e : 0#64 + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (0 + 8 + i) := by rw [BitVec.ofNat_add]; rfl
  rw [e, LtbFaultExit.readAt]
  constructor
  · rw [(CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.readByte _ (by omega)).1]
    have h : ∀ j, j < 32 → CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.pageByte (0 + 8 + j) = limbByte 0 0 0 0 j := by
      decide +kernel
    rw [h _ hi]
  · intro c hc level a d t hl
    rw [cfgAt_stF] at hc
    rw [memOf_stF] at hl
    exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.normalLeaf _ (by omega) c hc level a d t hl

private noncomputable def misses (x : BitVec 64) : Bool :=
  (cfgAt stF 0#64).all fun c =>
    (okResult (translate c CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.byteC ⟨true,false,false,true⟩ x)).isNone
private theorem test :
    (List.range 140).all (fun i => misses (0x1000#64 + BitVec.ofNat 64 i)) = true := by
  decide +kernel

private theorem absent (i : Nat) (hi : i < 140) :
    el0FetchPA? stF (0x1000#64 + BitVec.ofNat 64 i) = none := by
  have h := List.all_eq_true.mp test i (List.mem_range.mpr hi)
  unfold misses at h
  have hc : cfgAt stF (0x1000#64 + BitVec.ofNat 64 i) = cfgAt stF 0#64 :=
    SvebViewKeep.cfgAt_sameHalf _ _ _ (by
      rw [show 0x1000#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (4096 + i) from
        (BitVec.ofNat_add 4096 i).symm]
      simp only [BitVec.getLsbD_ofNat]
      simp [Nat.testBit_lt_two_pow (show 4096 + i < 2 ^ 55 by omega)])
  unfold el0FetchPA?
  rw [hc, memOf_stF, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.mem]
  cases e : cfgAt stF 0#64 with
  | none => rfl
  | some c =>
    rw [e] at h
    simp only [Option.all_some, Option.isNone_iff_eq_none] at h
    simp [h]

theorem contrast : ¬ XView 0x1000#64 0 0 0 0 0 0 0 0 0 0 stF := by
  intro h
  unfold XView at h
  rw [seeReset_stF] at h
  have hx := (h.1 0 (by decide)).2.2.2.2.1
  change (el0FetchPA? stF 0x1000#64).isSome at hx
  have h0 : el0FetchPA? stF 0x1000#64 = none := absent 0 (by decide)
  rw [h0] at hx
  cases hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem polled : ExitRB.Polled stF := by
  apply ExitRB.pollCheck_sound
  decide +kernel

theorem joint (real : Type) [SailReal real] [SailReal.Laws real] :
    InvR I0 hI0 (real := real) FormInventory.fullInventory 0 0 0 0 0 0 0 0
      (track stF.regs.gpr) 0 stF ∧
    XViewR 0x1000#64 (track stF.regs.gpr).x0 (track stF.regs.gpr).x1 0 0 0 0 0 0 0 0 stF ∧
    stF.regs._PC = 0x1000#64 + BitVec.ofNat 64 (4 * 0) ∧
    HostCfg (seeReset stF) ∧ IsaWitness.Release.Export.CardExitHcr.RouteQuiet (seeReset stF).regs ∧
    el0FetchPA? (seeReset stF) (seeReset stF).regs._PC = none ∧
    ∃ t, (__TopLevel (real := real) () : SailM Unit) (seeReset stF) = .ok () t ∧
      t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨c, acc, H, cs, wr, rs, al, _, _, t, cycle, ne⟩ := faultBundle real
  rw [seeReset_stF]
  refine ⟨?_, ?_, by rw [pc]; decide,
    ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultVhe.regime, LtbFaultExit.host.2, by decide +kernel⟩, .inl LtbFaultExit.host.2,
    LtbFaultExit.missing, t, cycle, ne⟩
  · unfold InvR
    rw [seeReset_stF]
    refine ⟨rfl, ⟨c, acc, H, cs, wr, rs, ?_, el, retryScope real _, ⟨H.ready, cs, LtbFaultExit.emu⟩,
      LtbFaultExit.userP, al, by decide +kernel, ?_, by decide +kernel⟩, ?_⟩
    · intro w s h
      obtain ⟨_, fail, _⟩ := fetchException real
      rw [fail] at h
      cases h
    · intro cfg hc
      have hb : (cfgAt stF stF.regs._PC).all (fun d => decide (d.oaBits < 56)) = true := by
        decide +kernel
      rw [hc] at hb
      exact of_decide_eq_true hb
    · intro hr
      have h0 := hr.1 0 (by decide)
      simp [LtbFaultExit.missing] at h0
  · refine ⟨?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, ?_, by decide⟩ <;> rw [seeReset_stF]
    · intro j hj i hi
      dsimp only
      intro h
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, absent _ (by omega)] at h
      cases h
    · exact LtbFaultExit.readDescDisjoint
    · exact fun i hi => .inl (zeroLimb i hi)
    · exact fun i hi => .inl (zeroLimb i hi)
    · exact backed _

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRWitnessB
