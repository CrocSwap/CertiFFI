/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.SynCoreStart
import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarLStart
import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWStart
import CertiFFI.Card.Rules.Release.Export.SveV1Closed
import CertiFFI.Card.Bridge.Release.Export.WalkCongr
/-!
# Single-transfer card views

The W11 table pages determine which translations succeed. Transport the two existing
permission checks along the descriptor reads, then use the fixture's own page for data.
-/
@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.SynCorePage
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
variable [d : SynCore.Input]
open CertiFFI.Card.Rules.Release.Export.SynCore
open Input (pageByte)
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

private def refMem : PhysMem := if d.writable then IscVarW.byteC else IscVarL.byteC

private theorem sameWalk (va : BitVec 64) (c : Cfg) (hc : cfgAt stS va = some c)
    (acc : Access) : translate c byteC acc va = translate c refMem acc va := by
  have hl := layout_F ⟨(va, c), hc⟩
  change ChainLayout c (memOf stS) W11.tbM W11.tbM 0x20000 at hl
  rw [mem] at hl
  symm
  apply IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk.readSetLocal
  intro a ha i hi
  obtain ⟨l, h, _, ub, _⟩ := chain_reads hl acc va a ha
  unfold W11.tbM at ub
  have hn : ¬ (a + i) / 4096 = 32 := by omega
  simp only [byteC, refMem, hn, ite_false]
  cases hw : d.writable <;> simp [IscVarW.byteC, IscVarL.byteC, hn]

omit d in
private theorem cfgL (v : BitVec 64) : cfgAt IscVarL.stS v = cfgAt base v :=
  WalkCongr.cfgAt_eq_of_walkRegsEq_closed (s1 := IscVarL.stS) (s2 := base)
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ v

omit d in
private theorem cfgW (v : BitVec 64) : cfgAt IscVarW.stS v = cfgAt base v :=
  WalkCongr.cfgAt_eq_of_walkRegsEq_closed (s1 := IscVarW.stS) (s2 := base)
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ v

/-- Every VA below `0x180` is in the lower half, where the configuration is that of VA 0. -/
private theorem cfgAt_low (i : Nat) (hi : i < 0x180) : cfgAt stS (BitVec.ofNat 64 i) = cfgAt stS
    0#64 :=
  CertiFFI.Card.Rules.Release.Export.SvebViewKeep.cfgAt_sameHalf stS _ _ (by
    simp only [BitVec.getLsbD_ofNat]
    simp [Nat.testBit_lt_two_pow (show i < 2 ^ 55 by omega)])

private theorem checkedAt (i : Nat) (hi : i < 0x180) (c : Cfg)
    (hc : cfgAt stS (BitVec.ofNat 64 i) = some c) :
    ((match okResult (translate c byteC ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
      with | some (pa, u) => pa == 0x20000 + i && u.isNone | none => false) &&
    (okResult (translate c byteC ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))).isSome &&
    decide (c.oaBits < 56)) = true := by
  rw [sameWalk _ _ hc, sameWalk _ _ hc]
  rw [cfgAt_low i hi, cfgBase] at hc
  unfold refMem
  cases hw : d.writable
  · have e := List.all_eq_true.mp IscVarL.chkAll i (List.mem_range.mpr hi)
    rw [cfgL, hc] at e
    exact e
  · have e := List.all_eq_true.mp IscVarW.chkAll i (List.mem_range.mpr hi)
    rw [cfgW, hc] at e
    exact e

theorem normalLeaf_F (p : {q : Nat // q < 0x180}) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf stS (BitVec.ofNat 64 p.1) := by
  intro c hc level a z t hl
  rw [mem, sameWalk _ _ hc] at hl
  rw [cfgBase] at hc
  unfold refMem at hl
  cases hw : d.writable <;> rw [hw] at hl
  · rw [← cfgL] at hc
    apply IscVarL.normalLeaf p.1 p.2 c hc level a z t
    rw [IscVarL.mem]
    exact hl
  · rw [← cfgW] at hc
    apply IscVarW.normalLeaf p.1 p.2 c hc level a z t
    rw [IscVarW.mem]
    exact hl

omit d in
theorem normalLeaf_F_nonempty : Nonempty {q : Nat // q < 0x180} :=
  ⟨⟨0x48, by decide⟩⟩

/-- **The card range's EL0 view at `stS`.** VA `i < 0x180` reads the code page's byte `i` and is
fetchable. -/
private theorem readByte (i : Nat) (hi : i < 0x180) :
    el0ReadByte? stS (BitVec.ofNat 64 i) = some (pageByte i) ∧
      (el0FetchPA? stS (BitVec.ofNat 64 i)).isSome := by
  unfold el0ReadByte? el0FetchPA?
  rcases h : cfgAt stS (BitVec.ofNat 64 i) with _ | cc
  · have := total (BitVec.ofNat 64 i)
    rw [h] at this
    cases this
  have hc := checkedAt i hi cc h
  simp only [Bool.and_eq_true] at hc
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
  have hb := backed_F ⟨0x20000 + i, .inr ⟨by omega, by omega⟩⟩
  have hpg : byteC (0x20000 + i) = pageByte i := by
    have h32 : (0x20000 + i) / 4096 = 32 := by omega
    have hmod : (0x20000 + i) % 4096 = i := by omega
    simp only [byteC, h32, hmod, ite_true]
  refine ⟨?_, ?_⟩
  · simp only [Option.bind_eq_bind, Option.bind_some, hR, need, applyUpdate]
    rw [show isMMIO (0x20000 + i) = false from hb.2]
    simp only [Bool.not_false, ite_true, Option.bind_some, SynCore.lookup]
    simp only [(W11.in_ram (0x20000 + i)).mpr (.inr ⟨by omega, by omega⟩), ↓reduceIte, hpg]
  · simp [hF]

section ClosedForms

/-- Closed form of `readByte` (C17, hypothesis-free); its precondition is inhabited:
`readByte_F_nonempty`. -/
theorem readByte_F (p : {q : Nat // q < 0x180}) :
    el0ReadByte? stS (BitVec.ofNat 64 p.1) = some (pageByte p.1) ∧
      (el0FetchPA? stS (BitVec.ofNat 64 p.1)).isSome :=
  @readByte d p.1 p.2

omit d in
theorem readByte_F_nonempty : Nonempty {q : Nat // q < 0x180} :=
  ⟨⟨0x48, by decide⟩⟩

/-- Closed form of `cfgAt_low` (C17, hypothesis-free); its precondition is inhabited:
`cfgAt_low_F_nonempty`. -/
theorem cfgAt_low_F (p : {q : Nat // q < 0x180}) :
    cfgAt stS (BitVec.ofNat 64 p.1) = cfgAt stS 0#64 :=
  @cfgAt_low d p.1 p.2

omit d in
theorem cfgAt_low_F_nonempty : Nonempty {q : Nat // q < 0x180} :=
  ⟨⟨0x48, by decide⟩⟩

end ClosedForms
end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.SynCorePage
