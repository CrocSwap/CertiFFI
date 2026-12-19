/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleMemory
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ControlDefs
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Decode

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private noncomputable def good (x : BitVec 64) : Bool :=
  match cfgAt initial x with
  | none => false
  | some c =>
    (match okResult (translate c byte ⟨false,true,false,true⟩ x) with
     | some (pa, u) => pa == x.toNat && u.isNone && !isMMIO pa
     | none => false) &&
    (okResult (translate c byte fetchAccess x)).isSome &&
    (translate c byte fetchAccess x).reads.all (fun a => a+8 ≤ 16384) &&
    (x.toNat / 4096 ∈ pages)

private theorem from_good {x : BitVec 64} (h : good x = true) :
    el0ReadByte? initial x = some (byte x.toNat) ∧
    (el0FetchPA? initial x).isSome ∧ Step.FetchBacked initial x := by
  unfold good at h
  cases hc : cfgAt initial x with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr,hf⟩,hw⟩,hp⟩ := h
    refine ⟨?_,?_,?_⟩
    · unfold el0ReadByte?
      rw [mem, hc]
      cases ho : okResult (translate c byte ⟨false,true,false,true⟩ x) with
      | none => simp [ho] at hr
      | some p =>
        rcases p with ⟨pa,u⟩
        simp only [ho, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
          Option.isNone_iff_eq_none] at hr
        obtain ⟨⟨rfl,rfl⟩,hm⟩ := hr
        have hl := lookup x.toNat
        rw [ite_eq_left ((in_ram _).mpr (.inr hp))] at hl
        simpa [ho, need, hm, applyUpdate] using hl
    · unfold el0FetchPA?
      rw [mem, hc]
      obtain ⟨⟨p,u⟩,he⟩ := Option.isSome_iff_exists.mp hf
      simp [fetchAccess] at he
      simp [he]
    · intro c' hc' a ha i hi
      rw [hc] at hc'
      cases hc'
      rw [mem] at ha
      have hb : a + 8 ≤ 16384 := by simpa using List.all_eq_true.mp hw a ha
      rw [lookup, ite_eq_left ((in_ram _).mpr (.inl (by omega)))]
      exact ⟨rfl, by unfold isMMIO; rw [show (a + i) >>> 16 = 0 by rw [Nat.shiftRight_eq_div_pow]; omega]; decide⟩

theorem static_resume : LineCert.WordStatic resumeWord :=
  (Decode.sound (w := resumeWord) (by decide +kernel)).1

open ArmFull in
theorem reset : seeReset initial = initial := by
  have h : initial.regs.bank_Int .SEE = -1 := by decide +kernel
  have e : Register.SEE.set (-1) initial.regs = initial.regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

private theorem goodLR : ∀ j : Fin 4, good (BitVec.ofNat 64 returnOff + BitVec.ofNat 64 j) = true := by
  decide +kernel

theorem atLR : codeWordAt initial (BitVec.ofNat 64 returnOff) resumeWord := by
  unfold codeWordAt
  rw [reset]
  have b0 := from_good (goodLR 0)
  have b1 := from_good (goodLR 1)
  have b2 := from_good (goodLR 2)
  have b3 := from_good (goodLR 3)
  refine ⟨_, _, _, _, ?_, ⟨b0.1, b1.1, b2.1, b3.1, b0.2.1, b1.2.1, b2.2.1, b3.2.1⟩, ?_⟩
  · decide +kernel
  · exact fun j hj => (from_good (goodLR ⟨j,hj⟩)).2.2

theorem outside : ¬ region 0 (BitVec.ofNat 64 returnOff) := by
  simp only [region, pc, base, wordIn, returnOff, entryOff, wordCount,
    Facts.lessThanBitOff, Facts.lessThanBitSize, Facts.allocSmallCoreOff,
    Facts.allocSmallCoreSize, Facts.decRefColdOff, Facts.decRefColdSize,
    Facts.miFreeOff, Facts.miFreeSize]
  rintro (⟨k,hk,eq⟩ | ⟨k,hk,eq⟩ | ⟨k,hk,eq⟩ | ⟨k,hk,eq⟩ | ⟨k,hk,eq⟩) <;>
    have he := congrArg BitVec.toNat eq <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 by rfl, Nat.zero_add] at he <;>
    omega

/-- A return into the loop fails the region check independently of the LR equality. -/
theorem reentry_rejected :
    ¬ continuation 0 { initial with regs := { regs with gpr := regs.gpr.set 30 (base 0) } } := by
  intro h
  exact h.2.1 (.inl ⟨0, by decide, by decide +kernel⟩)

theorem entry_continuation : continuation 0 initial :=
  ⟨rfl, outside, static_resume, atLR⟩

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
