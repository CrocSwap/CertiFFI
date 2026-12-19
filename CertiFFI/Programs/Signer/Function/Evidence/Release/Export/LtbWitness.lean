/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessWord
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessPage
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessMemory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessState
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessCheck
public import CertiFFI.Card.Tests.State.W11.Ram
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
/-!
# [X] A concrete lessThanBit entry state (A5, export)

`stC`: the W11 witness state (EL0, EL2&0, four table pages, one read-only 4K code page VA 0 ->
PA `0x20000`) with the lessThanBit card's 35 words at offset `0x80` of the code page in place of
W11's single `ADD`, PC = `0x80` and `PSTATE.SSBS = 1`. Every GPR stays 0, as at a Linux launch
(sve-v W6: `stC` is the launch state), so the card is entered with x0 = x1 = 0 (one object at
VA 0, zero limbs at `8..0x28`) and x30 = 0 (outside the line). The table pages are W11's, so every
walk reads the same descriptors. For the card's non-vacuity witness (TrustV, A5); deliberately
degenerate (one object, zero limbs, on the code page). The system side is in `LtbWitnessSys` and
`LtbWitnessStart`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

private theorem lookup_aux (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byteC j)) m).get? x =
      if x ∈ l then some (byteC x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup (x : Nat) :
    stC.mem.get? x = if x ∈ CertiFFI.Card.Tests.State.W11.ram then some (byteC x) else none := by
  unfold stC
  dsimp only
  rw [lookup_aux, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem mem : memOf stC = byteC := by
  funext x
  change stC.mem.getD x 0 = _
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, lookup]
  split
  · rfl
  · rename_i h
    rw [CertiFFI.Card.Tests.State.W11.in_ram] at h
    change 0#8 = byteC x
    have h32 : ¬ x / 4096 = 32 := by omega
    simp only [byteC, h32, ite_false]
    unfold CertiFFI.Card.Tests.State.W11.byte CertiFFI.Card.Tests.State.W11.word
    split
    · repeat' first | split | omega | simp
    · rfl

theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam stC x := by
  refine ⟨?_, ?_⟩
  · rw [lookup, ite_eq_left ((CertiFFI.Card.Tests.State.W11.in_ram x).mpr h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

/-- The table pages are W11's: below the code page the two memories agree. -/
theorem byteC_tables (x : Nat) (h : x < 0x20000) : byteC x = CertiFFI.Card.Tests.State.W11.byte x := by
  have h32 : ¬ x / 4096 = 32 := by omega
  simp only [byteC, h32, ite_false]

theorem pc : stC.regs._PC = 0x80#64 := by decide +kernel
theorem el : stC.regs.PSTATE.EL = 0#2 := by decide +kernel
theorem btype : stC.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
theorem il : stC.regs.PSTATE.IL = 0#1 := by decide +kernel
theorem btypeNext : Register.BTypeNext.get stC.regs = 0#2 := by decide +kernel
theorem ssbs : stC.regs.PSTATE.SSBS = 1#1 := by decide +kernel
theorem dit : stC.regs.PSTATE.DIT = 0#1 := by decide +kernel
/-- Every GPR is 0 (the launch registers). -/
theorem gpr_zero : stC.regs.gpr.toList.all (· == 0#64) = true := by decide +kernel
theorem x0 : stC.regs.gpr[0] = 0#64 := by decide +kernel
theorem x1 : stC.regs.gpr[1] = 0#64 := by decide +kernel
theorem x30 : stC.regs.gpr[30] = 0#64 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
/-- The check holds for every VA of the card's range `[0, 0x180)` (one configuration). -/
theorem chkAll : (List.range 0x180).all (fun i => chkC i (cfgAt stC 0#64)) = true := by
  decide +kernel

/-- Every VA below `0x180` is in the lower half, where the configuration is that of VA 0. -/
theorem cfgAt_low (i : Nat) (hi : i < 0x180) : cfgAt stC (BitVec.ofNat 64 i) = cfgAt stC 0#64 :=
  CertiFFI.Card.Rules.Release.Export.SvebViewKeep.cfgAt_sameHalf stC _ _ (by
    simp only [BitVec.getLsbD_ofNat]
    simp [Nat.testBit_lt_two_pow (show i < 2 ^ 55 by omega)])

/-- **The card range's EL0 view at `stC`.** VA `i < 0x180` reads the code page's byte `i` and is
fetchable. -/
theorem readByte (i : Nat) (hi : i < 0x180) :
    el0ReadByte? stC (BitVec.ofNat 64 i) = some (pageByte i) ∧
      (el0FetchPA? stC (BitVec.ofNat 64 i)).isSome := by
  have hc : chkC i (cfgAt stC (BitVec.ofNat 64 i)) = true := by
    rw [cfgAt_low i hi]
    have := chkAll
    rw [List.all_eq_true] at this
    exact this i (List.mem_range.mpr hi)
  unfold el0ReadByte? el0FetchPA?
  rcases h : cfgAt stC (BitVec.ofNat 64 i) with _ | cc
  · rw [h] at hc; cases hc
  rw [h] at hc
  simp only [chkC, Bool.and_eq_true] at hc
  obtain ⟨⟨hr, hf⟩, -⟩ := hc
  rw [mem]
  rcases hR : okResult (translate cc byteC ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
    with _ | ⟨pa, u⟩
  · rw [hR] at hr; cases hr
  rw [hR] at hr
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hr
  obtain ⟨rfl, rfl⟩ := hr
  rcases hF : okResult (translate cc byteC ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))
    with _ | ⟨pf, uf⟩
  · rw [hF] at hf; cases hf
  have hb := backed (0x20000 + i) (.inr ⟨by omega, by omega⟩)
  have hpg : byteC (0x20000 + i) = pageByte i := by
    have h32 : (0x20000 + i) / 4096 = 32 := by omega
    have hmod : (0x20000 + i) % 4096 = i := by omega
    simp only [byteC, h32, hmod, ite_true]
  refine ⟨?_, ?_⟩
  · simp only [Option.bind_eq_bind, Option.bind_some, hR, need, applyUpdate]
    rw [show isMMIO (0x20000 + i) = false from hb.2]
    simp only [Bool.not_false, ite_true, Option.bind_some, lookup]
    simp only [(CertiFFI.Card.Tests.State.W11.in_ram (0x20000 + i)).mpr (.inr ⟨by omega, by omega⟩), ↓reduceIte, hpg]
  · simp [hF]

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
