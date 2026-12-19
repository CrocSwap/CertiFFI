/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.C.Pattern.Dispatch
public import CertiFFI.Card.Execution.Release.Export.SveChangeRoute
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Trace
public import IsaWitness.Cycle.Interface.SveV1.MExit

public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.Pattern
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1.Pattern
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem changeByte {real : Type} [SailReal real] {s f x : State} {w : BitVec 32}
    {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    {k : DeltaKey} (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    (byte : ¬ RegisterKey k) :
    ∀ z, (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z → z.mem ≠ x.mem →
      ∃ va a, a.acctype = .AccessType_SVE ∧
        SveAbortTrace va a (Register.SEE.set k.desc.see x.regs) z := by
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  have ready := (reachedReady H reach).1 k
  have chip := (reachedMatch H matched reach).1
  cases k <;> try exact (byte trivial).elim
  case ld1bBr =>
    obtain ⟨a, rfl⟩ := Ld1bBr.encode_onto w hit
    refine dispatchChange (real := real) _ ld1bBrStep
      IsaWitness.Forms.Impl.Forms.Sve.Ld1bBr.body rfl
      a x ready chip ram mem inv true false (a.rm == 31#5)
      (loadFinish (Ld1bBr.encode a) false)
      ?_ rfl ?_
    · intro b
      simp only [loadFinish, Bool.false_eq_true, ite_false,
        Ld1bBr.field_rm, Ld1bBr.field_pg, Ld1bBr.field_rn, Ld1bBr.field_zt]
      rfl
    · intro h _
      change ((Ld1bBr.encode a).extractLsb' 16 5).toNat ≠ 31
      rw [Ld1bBr.field_rm]
      exact validBr h
  case ld1bBi =>
    obtain ⟨a, rfl⟩ := Ld1bBi.encode_onto w hit
    refine dispatchChange (real := real) _ ld1bBiStep
      IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.body rfl
      a x ready chip ram mem inv true true false
      (loadFinish (Ld1bBi.encode a) true)
      ?_ rfl ?_
    · intro b
      simp only [loadFinish, ite_true, Ld1bBi.field_imm4,
        Ld1bBi.field_pg, Ld1bBi.field_rn, Ld1bBi.field_zt]
      rfl
    · intro _ h; cases h
  case st1bBr =>
    obtain ⟨a, rfl⟩ := St1bBr.encode_onto w hit
    refine dispatchChange (real := real) _ st1bBrStep
      IsaWitness.Forms.Impl.Forms.Sve.St1bBr.body rfl
      a x ready chip ram mem inv false false (a.rm == 31#5)
      (storeFinish (St1bBr.encode a) false)
      ?_ rfl ?_
    · intro b
      simp only [storeFinish, Bool.false_eq_true, ite_false, St1bBr.field_size,
        St1bBr.field_rm, St1bBr.field_pg, St1bBr.field_rn, St1bBr.field_zt]
      rfl
    · intro h _
      change ((St1bBr.encode a).extractLsb' 16 5).toNat ≠ 31
      rw [St1bBr.field_rm]
      exact validBr h
  case st1bBi =>
    obtain ⟨a, rfl⟩ := St1bBi.encode_onto w hit
    refine dispatchChange (real := real) _ st1bBiStep
      IsaWitness.Forms.Impl.Forms.Sve.St1bBi.body rfl
      a x ready chip ram mem inv false true false
      (storeFinish (St1bBi.encode a) true)
      ?_ rfl ?_
    · intro b
      simp only [storeFinish, ite_true, St1bBi.field_size, St1bBi.field_imm4,
        St1bBi.field_pg, St1bBi.field_rn, St1bBi.field_zt]
      rfl
    · intro _ h; cases h

end CertiFFI.Card.Execution.Std.SveV1.Pattern
