/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Consumers
public import OSWitness.Standard.V1SealLinkProof
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.LinkConsumers
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The local bound applies to every event at a raw cycle occurrence,
including unclassified walk writes. No bound is needed at an atomic step. -/
@[expose] def LocalRange (S : Seal.Source) : Prop :=
  ∀ b, S.actual b → ∀ i st c, b.history.seq[i]? = some st → st.kind = .cycle →
    b.labels i = some c → ∀ e ∈ c.trace.log, Thread.InRange e

variable {g : Setup} {a : Input} {r : LaunchRecord} {real : Type} [SailReal real]
  {D : DeploymentConstraints r.os} {S : Seal.Source} {rp : Receipt → Nat → Prop}
  (inp : StructInputs r.vvar r.vdso r.fa real D r.tidOf r.main [SealFacts.filterWords]
    (obsOf S rp) (X g a r))

include inp

/-- Both sequential runs use the same actions and initial memory. Their
atomic predicates remain distinct. The labels refer to these very actions. -/
theorem paired {b : Receipt} (hb : S.actual b) :
    b.run.init = b.start.mem ∧
    SCRun real (S.atomicOK b) b.run.init b.history.seq ∧
    SeqRunK r.os real D r.tidOf r.main b.run b.kernel b.history.seq b.history.ks ∧
    Aligned b.history.seq b.labels := by
  have o := (inp.exec b hb).1
  have f := structLink inp b hb
  exact ⟨o.init, o.init.symm ▸ o.sc, f.run, f.aligned⟩

theorem localRange_of_cov (h : SealCovRange S.actual) : LocalRange S := by
  intro b hb i st c hi hc ho e he
  have pos := (structLink inp b hb).aligned.atCycle hi hc
  exact (h b hb _ c (pos.trans ho) e he).2

omit inp in
private theorem ordinary {P : Prop} (h : P ∨ False) : P := h.resolve_right id

omit inp in
private theorem classified {log : List ConcurrencyInterfaceV1.Event}
    (walk : Thread.CoveredTTW Thread.armCls log) {e} (he : e ∈ log) :
    SealCovered e := by
  cases e with
  | memWrite pa n va kind value tag =>
    cases kind <;> cases value <;> first | exact True.intro | exact ordinary (walk _ he)
  | _ => exact True.intro

/-- Under the per-log TTW condition, classification is automatic. This leaves
precisely the local address bounds, even when the log has walk writes. -/
theorem coverage (walk : TTWCoveredArm (obsOf S rp)) :
    SealCovRange S.actual ↔ LocalRange S := by
  refine ⟨localRange_of_cov inp, fun bounds => ?_⟩
  apply range structLink inp walk
  intro b hb i st c hi hc ho hw e he
  exact ⟨classified hw he, bounds b hb i st c hi hc ho e he⟩

end CertiFFI.Programs.Signer.Runtime.Seal.LinkConsumers
end
