/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
public import CertiFFI.Card.Entry.CallSafety.RetryPlan
/-! Conditional selects, conditional compares and branches: each may be cut off and started again, for any operands. Proved once here,
so no program needs a retry proof of its own. `CallSafety.RetryLookup` collects them. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Replayed
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
open CertiFFI.Card.Walk CertiFFI.Card.Entry
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms OSWitness.Machine
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.BtiStep (ExecSpec cases bumps)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000
theorem gprIn31 (n : Nat) (h : n < 31) : Loc.gpr ⟨n, h⟩ ∈ replayWrites := by
  have all : ∀ i : Fin 31, Loc.gpr i ∈ replayWrites := by decide +kernel
  exact all ⟨n, h⟩
theorem csel (x : Conditional.Csel.Fields) {d : Nat} : Replayable (.csel x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h idle
  have st : Static regLimits Conditional.Csel.data := Limits.ofTest (by decide +kernel)
  refine ⟨_, Conditional.Csel.data, regLimits, x, rfl, st, rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro c hc
  have kit := h.kit.restrict (S := openReads (Conditional.Csel.data).reads) fun l hl => h.reads (openReads_mono st.reads hl)
  refine ReadyAt.single kit h.ref h.act (see := (Conditional.Csel.form).seeIndex) (ks := [])
    (q := Conditional.execProg (.select false false) (Conditional.Csel.operands x)) ?_ ?_
  · cases hc with
    | head => exact ⟨false, rfl⟩
    | tail _ rest => cases rest with
      | head => exact ⟨true, rfl⟩
      | tail _ more => cases more
  refine ReadyAt.opened (conditionalBlind _ _) ?_
  apply ReadyAt.bumpsOf kit
  apply ReadyAt.test kit
  all_goals apply ReadyAt.idleSample kit
  all_goals first
    | exact idle
    | (intro l hl; first
        | (cases hl; done)
        | (simp only [Conditional.footprint] at hl; split at hl <;> first
            | (rw [List.mem_singleton] at hl; subst hl; exact gprIn31 _ _)
            | (cases hl; done))
        | (simp only [Conditional.footprint, List.mem_singleton] at hl; subst hl; decide +kernel))
    | (simp only [Conditional.update]
       first | exact idle | (unfold AddSubShift.writeX64; split <;> exact idle))
theorem csinc (x : Conditional.Csinc.Fields) {d : Nat} : Replayable (.csinc x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h idle
  have st : Static regLimits Conditional.Csinc.data := Limits.ofTest (by decide +kernel)
  refine ⟨_, Conditional.Csinc.data, regLimits, x, rfl, st, rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro c hc
  have kit := h.kit.restrict (S := openReads (Conditional.Csinc.data).reads) fun l hl => h.reads (openReads_mono st.reads hl)
  refine ReadyAt.single kit h.ref h.act (see := (Conditional.Csinc.form).seeIndex) (ks := [])
    (q := Conditional.execProg (.select true false) (Conditional.Csinc.operands x)) ?_ ?_
  · cases hc with
    | head => exact ⟨false, rfl⟩
    | tail _ rest => cases rest with
      | head => exact ⟨true, rfl⟩
      | tail _ more => cases more
  refine ReadyAt.opened (conditionalBlind _ _) ?_
  apply ReadyAt.bumpsOf kit
  apply ReadyAt.test kit
  all_goals apply ReadyAt.idleSample kit
  all_goals first
    | exact idle
    | (intro l hl; first
        | (cases hl; done)
        | (simp only [Conditional.footprint] at hl; split at hl <;> first
            | (rw [List.mem_singleton] at hl; subst hl; exact gprIn31 _ _)
            | (cases hl; done))
        | (simp only [Conditional.footprint, List.mem_singleton] at hl; subst hl; decide +kernel))
    | (simp only [Conditional.update]
       first | exact idle | (unfold AddSubShift.writeX64; split <;> exact idle))
theorem csinv (x : Conditional.Csinv.Fields) {d : Nat} : Replayable (.csinv x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h idle
  have st : Static regLimits Conditional.Csinv.data := Limits.ofTest (by decide +kernel)
  refine ⟨_, Conditional.Csinv.data, regLimits, x, rfl, st, rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro c hc
  have kit := h.kit.restrict (S := openReads (Conditional.Csinv.data).reads) fun l hl => h.reads (openReads_mono st.reads hl)
  refine ReadyAt.single kit h.ref h.act (see := (Conditional.Csinv.form).seeIndex) (ks := [])
    (q := Conditional.execProg (.select false true) (Conditional.Csinv.operands x)) ?_ ?_
  · cases hc with
    | head => exact ⟨false, rfl⟩
    | tail _ rest => cases rest with
      | head => exact ⟨true, rfl⟩
      | tail _ more => cases more
  refine ReadyAt.opened (conditionalBlind _ _) ?_
  apply ReadyAt.bumpsOf kit
  apply ReadyAt.test kit
  all_goals apply ReadyAt.idleSample kit
  all_goals first
    | exact idle
    | (intro l hl; first
        | (cases hl; done)
        | (simp only [Conditional.footprint] at hl; split at hl <;> first
            | (rw [List.mem_singleton] at hl; subst hl; exact gprIn31 _ _)
            | (cases hl; done))
        | (simp only [Conditional.footprint, List.mem_singleton] at hl; subst hl; decide +kernel))
    | (simp only [Conditional.update]
       first | exact idle | (unfold AddSubShift.writeX64; split <;> exact idle))
theorem csneg (x : Conditional.Csneg.Fields) {d : Nat} : Replayable (.csneg x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h idle
  have st : Static regLimits Conditional.Csneg.data := Limits.ofTest (by decide +kernel)
  refine ⟨_, Conditional.Csneg.data, regLimits, x, rfl, st, rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro c hc
  have kit := h.kit.restrict (S := openReads (Conditional.Csneg.data).reads) fun l hl => h.reads (openReads_mono st.reads hl)
  refine ReadyAt.single kit h.ref h.act (see := (Conditional.Csneg.form).seeIndex) (ks := [])
    (q := Conditional.execProg (.select true true) (Conditional.Csneg.operands x)) ?_ ?_
  · cases hc with
    | head => exact ⟨false, rfl⟩
    | tail _ rest => cases rest with
      | head => exact ⟨true, rfl⟩
      | tail _ more => cases more
  refine ReadyAt.opened (conditionalBlind _ _) ?_
  apply ReadyAt.bumpsOf kit
  apply ReadyAt.test kit
  all_goals apply ReadyAt.idleSample kit
  all_goals first
    | exact idle
    | (intro l hl; first
        | (cases hl; done)
        | (simp only [Conditional.footprint] at hl; split at hl <;> first
            | (rw [List.mem_singleton] at hl; subst hl; exact gprIn31 _ _)
            | (cases hl; done))
        | (simp only [Conditional.footprint, List.mem_singleton] at hl; subst hl; decide +kernel))
    | (simp only [Conditional.update]
       first | exact idle | (unfold AddSubShift.writeX64; split <;> exact idle))
theorem ccmpReg (x : Conditional.CcmpReg.Fields) {d : Nat} : Replayable (.ccmpReg x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h idle
  have st : Static regLimits Conditional.CcmpReg.data := Limits.ofTest (by decide +kernel)
  refine ⟨_, Conditional.CcmpReg.data, regLimits, x, rfl, st, rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro c hc
  have kit := h.kit.restrict (S := openReads (Conditional.CcmpReg.data).reads) fun l hl => h.reads (openReads_mono st.reads hl)
  refine ReadyAt.single kit h.ref h.act (see := (Conditional.CcmpReg.form).seeIndex) (ks := [])
    (q := Conditional.execProg (.compareReg true) (Conditional.CcmpReg.operands x)) ?_ ?_
  · cases hc with
    | head => exact ⟨false, rfl⟩
    | tail _ rest => cases rest with
      | head => exact ⟨true, rfl⟩
      | tail _ more => cases more
  refine ReadyAt.opened (conditionalBlind _ _) ?_
  apply ReadyAt.bumpsOf kit
  apply ReadyAt.test kit
  all_goals apply ReadyAt.idleSample kit
  all_goals first
    | exact idle
    | (intro l hl; first
        | (cases hl; done)
        | (simp only [Conditional.footprint] at hl; split at hl <;> first
            | (rw [List.mem_singleton] at hl; subst hl; exact gprIn31 _ _)
            | (cases hl; done))
        | (simp only [Conditional.footprint, List.mem_singleton] at hl; subst hl; decide +kernel))
    | (simp only [Conditional.update]
       first | exact idle | (unfold AddSubShift.writeX64; split <;> exact idle))
theorem ccmpImm (x : Conditional.CcmpImm.Fields) {d : Nat} : Replayable (.ccmpImm x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h idle
  have st : Static regLimits Conditional.CcmpImm.data := Limits.ofTest (by decide +kernel)
  refine ⟨_, Conditional.CcmpImm.data, regLimits, x, rfl, st, rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro c hc
  have kit := h.kit.restrict (S := openReads (Conditional.CcmpImm.data).reads) fun l hl => h.reads (openReads_mono st.reads hl)
  refine ReadyAt.single kit h.ref h.act (see := (Conditional.CcmpImm.form).seeIndex) (ks := [])
    (q := Conditional.execProg (.compareImm true) (Conditional.CcmpImm.operands x)) ?_ ?_
  · cases hc with
    | head => exact ⟨false, rfl⟩
    | tail _ rest => cases rest with
      | head => exact ⟨true, rfl⟩
      | tail _ more => cases more
  refine ReadyAt.opened (conditionalBlind _ _) ?_
  apply ReadyAt.bumpsOf kit
  apply ReadyAt.test kit
  all_goals apply ReadyAt.idleSample kit
  all_goals first
    | exact idle
    | (intro l hl; first
        | (cases hl; done)
        | (simp only [Conditional.footprint] at hl; split at hl <;> first
            | (rw [List.mem_singleton] at hl; subst hl; exact gprIn31 _ _)
            | (cases hl; done))
        | (simp only [Conditional.footprint, List.mem_singleton] at hl; subst hl; decide +kernel))
    | (simp only [Conditional.update]
       first | exact idle | (unfold AddSubShift.writeX64; split <;> exact idle))
theorem ccmnImm (x : Conditional.CcmnImm.Fields) {d : Nat} : Replayable (.ccmnImm x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h idle
  have st : Static regLimits Conditional.CcmnImm.data := Limits.ofTest (by decide +kernel)
  refine ⟨_, Conditional.CcmnImm.data, regLimits, x, rfl, st, rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro c hc
  have kit := h.kit.restrict (S := openReads (Conditional.CcmnImm.data).reads) fun l hl => h.reads (openReads_mono st.reads hl)
  refine ReadyAt.single kit h.ref h.act (see := (Conditional.CcmnImm.form).seeIndex) (ks := [])
    (q := Conditional.execProg (.compareImm false) (Conditional.CcmnImm.operands x)) ?_ ?_
  · cases hc with
    | head => exact ⟨false, rfl⟩
    | tail _ rest => cases rest with
      | head => exact ⟨true, rfl⟩
      | tail _ more => cases more
  refine ReadyAt.opened (conditionalBlind _ _) ?_
  apply ReadyAt.bumpsOf kit
  apply ReadyAt.test kit
  all_goals apply ReadyAt.idleSample kit
  all_goals first
    | exact idle
    | (intro l hl; first
        | (cases hl; done)
        | (simp only [Conditional.footprint] at hl; split at hl <;> first
            | (rw [List.mem_singleton] at hl; subst hl; exact gprIn31 _ _)
            | (cases hl; done))
        | (simp only [Conditional.footprint, List.mem_singleton] at hl; subst hl; decide +kernel))
    | (simp only [Conditional.update]
       first | exact idle | (unfold AddSubShift.writeX64; split <;> exact idle))
theorem jump (x : BitVec 26) {d : Nat} : Replayable (.jump x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inl (.jump ?_)⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Listing.Op.encode, Branch.B.encode, Branch.immediateWord, HAppend.hAppend, Append.append]
  simp only [BitVec.append_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  (repeat' split) <;> first | rfl | omega | (simp; done) | (congr 1; omega) | (simp [*]; done) | (simp [*]; congr 1; omega) | (simp [*]; intros; omega) | (obtain rfl : i = 31 := (by omega); simp; done) | trace_state
theorem bl (x : BitVec 26) {d : Nat} : Replayable (.bl x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inl (.link ?_)⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Listing.Op.encode, Branch.BL.encode, Branch.immediateWord, HAppend.hAppend, Append.append]
  simp only [BitVec.append_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  (repeat' split) <;> first | rfl | omega | (simp; done) | (congr 1; omega) | (simp [*]; done) | (simp [*]; congr 1; omega) | (simp [*]; intros; omega) | (obtain rfl : i = 31 := (by omega); simp; done) | trace_state
theorem ret (x : Branch.RET.Fields) {d : Nat} : Replayable (.ret x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inl (.ret ?_)⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Listing.Op.encode, Branch.RET.encode, HAppend.hAppend, Append.append]
  simp only [BitVec.append_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  (repeat' split) <;> first | rfl | omega | (simp; done) | (congr 1; omega) | (simp [*]; done) | (simp [*]; congr 1; omega) | (simp [*]; intros; omega) | (obtain rfl : i = 31 := (by omega); simp; done) | trace_state
theorem cbz (x : Branch.CBZ.Fields) {d : Nat} : Replayable (.cbz x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inl (.compare ?_)⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Listing.Op.encode, Branch.CBZ.encode, HAppend.hAppend, Append.append]
  simp only [BitVec.append_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  (repeat' split) <;> first | rfl | omega | (simp; done) | (congr 1; omega) | (simp [*]; done) | (simp [*]; congr 1; omega) | (simp [*]; intros; omega) | (obtain rfl : i = 31 := (by omega); simp; done) | trace_state
theorem cbnz (x : Branch.CBNZ.Fields) {d : Nat} : Replayable (.cbnz x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inl (.compareNonzero ?_)⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Listing.Op.encode, Branch.CBNZ.encode, HAppend.hAppend, Append.append]
  simp only [BitVec.append_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  (repeat' split) <;> first | rfl | omega | (simp; done) | (congr 1; omega) | (simp [*]; done) | (simp [*]; congr 1; omega) | (simp [*]; intros; omega) | (obtain rfl : i = 31 := (by omega); simp; done) | trace_state
theorem tbz (x : Branch.TBZ.Fields) {d : Nat} : Replayable (.tbz x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inl (.bitZero ?_)⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Listing.Op.encode, Branch.TBZ.encode, HAppend.hAppend, Append.append]
  simp only [BitVec.append_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  (repeat' split) <;> first | rfl | omega | (simp; done) | (congr 1; omega) | (simp [*]; done) | (simp [*]; congr 1; omega) | (simp [*]; intros; omega) | (obtain rfl : i = 31 := (by omega); simp; done) | trace_state
theorem tbnz (x : Branch.TBNZ.Fields) {d : Nat} : Replayable (.tbnz x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inl (.bitNonzero ?_)⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have word (y : Branch.TBNZ.Fields) : Branch.TBNZ.data.encode y = y.b5 +++ 55#7 +++ y.b40 +++ y.imm14 +++ y.Rt := rfl
  simp only [Listing.Op.encode, word, HAppend.hAppend, Append.append]
  simp only [BitVec.append_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  (repeat' split) <;> first | rfl | omega | (simp; done) | (congr 1; omega) | (simp [*]; done) | (simp [*]; congr 1; omega) | (simp [*]; intros; omega) | (obtain rfl : i = 31 := (by omega); simp; done) | trace_state
theorem condBranch (x : Branch.BCond.Fields) {d : Nat} : Replayable (.condBranch x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inl (.cond ?_)⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Listing.Op.encode, Branch.BCond.encode, HAppend.hAppend, Append.append]
  simp only [BitVec.append_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  (repeat' split) <;> first | rfl | omega | (simp; done) | (congr 1; omega) | (simp [*]; done) | (simp [*]; congr 1; omega) | (simp [*]; intros; omega) | (obtain rfl : i = 31 := (by omega); simp; done) | trace_state
end CertiFFI.Card.Entry.Replayed
end
