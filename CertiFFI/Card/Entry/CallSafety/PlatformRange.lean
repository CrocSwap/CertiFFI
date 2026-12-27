/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformTree

/-! Check only the requested bytes. A successful walk must read the
byte from its absolute source index, independent of payload and registers. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Mapping

def okByte (m : Mapping) (i : Nat) : Option Cfg → Bool
  | none => false
  | some c =>
    let q := BitVec.ofNat 64 i
    let rd := translate c m.tableByte ⟨false, true, false, true⟩ q
    let fe := translate c m.tableByte ⟨true, false, false, true⟩ q
    (match okResult rd with
      | some (pa, u) => decide (m.cut ≤ pa ∧ pa < m.stop ∧ isMMIO pa = false ∧
          m.source pa = i) && u.isNone
      | none => false) && (okResult fe).isSome &&
    (match rd.leaf with
      | some (_, _, desc, _) => !(c.attrs ⟨false, true, false, true⟩ desc.toNat).device
      | none => true) && okGuarded fe == some false

def rangeOK (m : Mapping) (base n : Nat) : Bool :=
  m.checked && decide (base + n ≤ 2^48) &&
    (List.range n).all fun j => m.okByte (base + j) (cfgAt SynCore.base 0#64)

structure ByteOK (m : Mapping) (i : Nat) : Prop where
  valid : m.checked = true
  fit : i < 2^48
  walk : m.okByte i (cfgAt SynCore.base 0#64) = true

variable {m : Mapping} {i : Nat}

theorem byteOfRange {base n : Nat} (h : m.rangeOK base n = true)
    (j : Nat) (hj : j < n) : ByteOK m (base + j) := by
  simp only [rangeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, by omega, h.2 j (List.mem_range.mpr hj)⟩

variable [d : SynCore.Input] {entry : BitVec 64}

private theorem checkAt (hi : ByteOK m i) {c : Cfg}
    (hc : cfgAt (state m entry) (BitVec.ofNat 64 i) = some c) : m.okByte i (some c) = true := by
  have fit := hi.fit
  have half : cfgAt (state m entry) (BitVec.ofNat 64 i) = cfgAt (state m entry) 0#64 :=
    SvebViewKeep.cfgAt_sameHalf (state m entry) _ _ (by
      simp only [BitVec.getLsbD_ofNat]
      simp [Nat.testBit_lt_two_pow (show i < 2 ^ 55 by omega)])
  rw [half, cfg] at hc
  rw [← hc]
  exact hi.walk

theorem ByteOK.normal (hi : ByteOK m i) (entry : BitVec 64) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (state m entry) (BitVec.ofNat 64 i) := by
  intro c hc level a desc t hl
  have h := checkAt hi hc
  rw [Mapping.walk hi.valid hc] at hl
  simp only [okByte, Bool.and_eq_true] at h
  simpa only [hl, Bool.not_eq_true'] using h.1.2

theorem ByteOK.read (hi : ByteOK m i) (entry : BitVec 64) :
    el0ReadByte? (state m entry) (BitVec.ofNat 64 i) = some (d.pageByte i) ∧
    (el0FetchPA? (state m entry) (BitVec.ofNat 64 i)).isSome := by
  unfold el0ReadByte? el0FetchPA?
  rcases h : cfgAt (state m entry) (BitVec.ofNat 64 i) with _ | c
  · have someCfg := m.total entry (BitVec.ofNat 64 i)
    rw [h] at someCfg
    cases someCfg
  have chk := checkAt hi h
  simp only [okByte, Bool.and_eq_true] at chk
  obtain ⟨⟨⟨hr,hf⟩,_⟩,_⟩ := chk
  simp only [Option.bind_eq_bind, Option.bind_some, Mapping.walk hi.valid h]
  rcases eq : okResult (translate c m.tableByte ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
      with _ | ⟨pa,u⟩
  · rw [eq] at hr; cases hr
  rw [eq] at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hr
  obtain ⟨⟨lo,upper,noIO,src⟩,rfl⟩ := hr
  refine ⟨?_, ?_⟩
  · simp only [Option.bind_some, need, applyUpdate, noIO, Bool.not_false, ite_true,
      m.lookup entry upper, byte, Nat.not_lt.mpr lo, ite_false, src]
  · rcases eqf : okResult (translate c m.tableByte ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))
        with _ | ⟨pf,uf⟩
    · rw [eqf] at hf; cases hf
    simp

/-- The page of a checked byte is not guarded, so any `BTYPE` may enter it. -/
theorem ByteOK.unguarded (hi : ByteOK m i) (entry : BitVec 64) :
    el0FetchGuarded? (state m entry) (BitVec.ofNat 64 i) = some false := by
  unfold el0FetchGuarded?
  rcases h : cfgAt (state m entry) (BitVec.ofNat 64 i) with _ | c
  · have someCfg := m.total entry (BitVec.ofNat 64 i)
    rw [h] at someCfg
    cases someCfg
  have chk := checkAt hi h
  simp only [okByte, Bool.and_eq_true, beq_iff_eq] at chk
  simp only [Option.bind_eq_bind, Option.bind_some, Mapping.walk hi.valid h]
  exact chk.2

theorem fetchBacked (h : m.checked = true) (entry v : BitVec 64) :
    IsaWitness.Release.Export.CodeFetchView.FetchBacked (state m entry) v := by
  intro c hc a ha j hj
  obtain ⟨present, mmio⟩ := walkBacked h hc ha j hj
  simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

end Mapping
end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
