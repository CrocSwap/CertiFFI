/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealLdpPost
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open OSWitness.Machine

private theorem residentPost {t : State}
    (h : ∀ i, i < 0x180 → (el0ReadByte? t (BitVec.ofNat 64 i)).isSome ∧
        (el0FetchPA? t (BitVec.ofNat 64 i)).isSome) :
    ResidentX 0x80#64 0#64 0#64 t := by
  have small (q : BitVec 64) (hq : InFc 0x80#64 0#64 0#64 q) : q.toNat < 0x180 := by
    rcases hq with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩ <;> bv_omega
  have both (q : BitVec 64) (hq : InFc 0x80#64 0#64 0#64 q) :
      (el0ReadByte? t q).isSome ∧ (el0FetchPA? t q).isSome := by
    simpa using h q.toNat (small q hq)
  exact ⟨fun q hq => (both q hq).1, fun j hj => (both _ (.inl ⟨j, hj, rfl⟩)).2⟩

/-- D2504. A single successful LDP from the sealed entry. All fields describe
the same post state, including the instruction-fetch and data-read views. -/
theorem cycleResident (real : Type) [Sail.SailReal real] [Sail.SailReal.Laws real] (off : Nat) :
    ∃ t, SailCycleV42 real stR t ∧ t.regs.PSTATE.EL = 0#2 ∧
      t.regs._PC = (lbW off + BitVec.ofNat 64 off) + 4 ∧
      CardEntryS (lbW off + BitVec.ofNat 64 off) 0#64 0#64 t ∧
      ResidentX (lbW off + BitVec.ofNat 64 off) 0#64 0#64 t := by
  obtain ⟨t, hc, hp, _, _, hv, rdd, leaf, backed, regime, tge, irq, chip, os, run,
    scope, emu, user, cfg, btn, feat, offFeat, tlb, enc⟩ := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealLdp.ldp0_post real
  have dataLeaf (i : Nat) (hi : i < 32) :
      ReadReadyView.NormalLeaf (seeReset t) (0#64 + 8 + BitVec.ofNat 64 i) := by
    rw [show (0#64 + 8 + BitVec.ofNat 64 i) = BitVec.ofNat 64 (8 + i) by bv_omega]
    exact leaf _ (by omega)
  rw [base_80]
  refine ⟨t, ?_, hc.2.2.2, hp, {
    rdd := rdd
    leafA := fun i hi _ => dataLeaf i hi
    leafB := fun i hi _ => dataLeaf i hi
    walks := fun _ _ c h => backed _ c h _
    host := ⟨regime, tge, irq⟩
    chip := chip
    os := os
    run := run
    cfgScope := scope
    emu := emu
    user := user
    cfg0 := cfg
    btypeNext := btn
    feat := feat
    featOff := offFeat
    tlb := tlb
    a64 := by rw [enc]; intro h; cases h }, residentPost hv⟩
  unfold SailCycleV42
  have hreset : resetSeeV42 stR = stR := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS
  rw [hreset]
  exact hc.1

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
