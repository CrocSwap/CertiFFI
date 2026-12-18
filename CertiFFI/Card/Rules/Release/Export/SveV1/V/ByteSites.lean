/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.BytePath
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Lanes
public import IsaWitness.Release.Export.SveV1.B
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Trace

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {real : Type} [SailReal real] {s f x : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem loadSitePath (a : Ld1bBi.Fields) (base : a.rn.toNat ≠ 31)
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn (Ld1bBi.encode a)) :
    let res := (__DecodeExecute (real := real) .__A64 (Ld1bBi.encode a) : SailM Unit) x
    let entry := Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs
    let vl := (lengthAt x.regs).toNat
    (∀ t, res = .ok () t → ∃ val, t.regs = SimdReg.updateZ (Ld1bBi.zt a) val entry) ∧
    ∀ t, res = .error (.User (.Error_ExceptionTaken ())) t →
      (SveGateReceipt entry t ∧ t.regs.__BranchTaken = true ∧ t.regs.PSTATE.EL ≠ EL0) ∨
      ∃ u, u.regs = entry ∧ u.mem = x.mem ∧ CycleExecReady u ∧
        (Ld1bBi.finish a vl).run u = .error (.User (.Error_ExceptionTaken ())) t ∧
        Ld1bBi.AbortTrace a vl u t := by
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  refine byteSitePath (real := real) _ ld1bBiStep IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.body
    rfl a x ((reachedReady H reach).1 _) (reachedMatch H matched reach).1 inv
    (Ld1bBi.finish a) (fun _ => rfl)
    (fun t => ∃ v, t.regs = SimdReg.updateZ (Ld1bBi.zt a) v
      (Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs))
    (Ld1bBi.AbortTrace a (lengthAt x.regs).toNat) ?_
  intro u hr hm
  rcases loadSite a (lengthAt x.regs).toNat base ram mem inv hr hm with
    ⟨t, v, ran, eq⟩ | fault
  · rw [hr] at eq
    exact .inl ⟨t, ran, v, eq⟩
  · exact .inr fault

theorem storeSitePath (a : St1bBi.Fields) (base : a.rn.toNat ≠ 31) (width : St1bBi.width a = 8)
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn (St1bBi.encode a)) :
    let res := (__DecodeExecute (real := real) .__A64 (St1bBi.encode a) : SailM Unit) x
    let entry := Register.SEE.set DeltaKey.st1bBi.desc.see x.regs
    let vl := (lengthAt x.regs).toNat
    (∀ t, res = .ok () t → t.regs = entry) ∧
    ∀ t, res = .error (.User (.Error_ExceptionTaken ())) t →
      (SveGateReceipt entry t ∧ t.regs.__BranchTaken = true ∧ t.regs.PSTATE.EL ≠ EL0) ∨
      ∃ u, u.regs = entry ∧ u.mem = x.mem ∧ CycleExecReady u ∧
        (St1bBi.finish a vl).run u = .error (.User (.Error_ExceptionTaken ())) t ∧
        St1bBi.St1bBiFault a vl u t := by
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  refine byteSitePath (real := real) _ st1bBiStep IsaWitness.Forms.Impl.Forms.Sve.St1bBi.body
    rfl a x ((reachedReady H reach).1 _) (reachedMatch H matched reach).1 inv
    (St1bBi.finish a) (fun _ => rfl)
    (fun t => t.regs = Register.SEE.set DeltaKey.st1bBi.desc.see x.regs)
    (St1bBi.St1bBiFault a (lengthAt x.regs).toNat) ?_
  intro u hr hm
  rcases storeSite a (lengthAt x.regs).toNat base width ram mem inv hr hm with
    ⟨t, ran, eq⟩ | fault
  · exact .inl ⟨t, ran, eq.trans hr⟩
  · exact .inr fault

end CertiFFI.Card.Rules.Std.SveV1
