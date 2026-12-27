/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistorySegment
public import CertiFFI.Programs.Signer.Function.Card.ContractRepack
public import CertiFFI.Card.Rules.Release.Export.CT0LdpHcall
public import CertiFFI.Card.Rules.Release.Export.CT0ViewDecode

open IsaWitness.Release.Export.SveV1Closed (modelFacts_Add_PairReads modelFacts_ForArch step_S3ExecSet step_StepFacts)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open CertiFFI.Programs.Signer.Function.Card.ContractRepack
open OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
set_option autoImplicit false
attribute [local instance] step_StepFacts step_S3ExecSet modelFacts_ForArch modelFacts_Add_PairReads

/-- With unchanged physical memory the original B2 system facts supply
all B3 memory checks. Environment steps may still have changed the kernel
record, and the states need not agree on draw occurrences. -/
theorem segment_memory_of_eq {O : OSContract} {D : DeploymentConstraints O}
    {tid : O.Tid} {k l : O.K} {a p : State} {base pa pb : BitVec 64}
    (entry : CardEntryS base pa pb a) (resident : ResidentX base pa pb a)
    (chain : EnvChain O D tid k a l p) (mem : p.mem = a.mem) :
    DataMemoryBacked (seeReset p) ∧
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset p) ∧
    (∀ va, cardRd pa pb va → (Translate.el0ReadByte? (seeReset p) va).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset p) va) ∧
    ResidentX base pa pb p := by
  have regs := envChain_regs chain
  have reset := regs.seeReset
  have memory : (seeReset p).mem = (seeReset a).mem := mem
  have v := PendFacts.viewKeep_of_pend reset memory
  have raw := PendFacts.viewKeep_of_pend regs mem
  have be : LdstKit.BigEnd.bigEndPre (seeReset a).regs :=
    ⟨entry.run.el0, entry.run.aarch64, entry.chip.noAArch32Above, entry.chip.aa64el0⟩
  refine ⟨PendFacts.dataBacked_of_pend reset memory be entry.os.dataBacked,
    v.sep entry.rdd, ?_, ?_, fun j hj => raw.fetch _ (resident.2 j hj)⟩
  · rintro va ⟨i, hi, rfl | rfl⟩ h
    · rw [v.readByte] at h
      exact v.leaf _ (entry.leafA i hi h)
    · rw [v.readByte] at h
      exact v.leaf _ (entry.leafB i hi h)
  · intro va hv
    rw [raw.readByte]
    exact resident.1 va hv

/-- Use current-state checks at i when the segment to the action at i
has no net memory change. Demand fresh checks only on a changed memory.
Kernel exclusions for ViewKept remain independent. -/
theorem segEnds_memory {O : OSContract} {real : Type} [Sail.SailReal real]
    {D : DeploymentConstraints O} {tidOf : Nat → O.Tid} {main i0 i : Nat}
    {x : RealRun} {s0 a p : State} {kS k l : O.K} {seq : List RunStep} {ks vs : List O.K}
    {base pa pb ret : BitVec 64}
    (view : SuffixViewAt O real D tidOf main x s0 kS seq ks vs)
    (allMain : ∀ (m : Nat) (t : RunStep), seq[m]? = some t → t.n = main)
    (prior : ∀ s, InWindowS main s0 seq i0 ret i → sufPrev main s0 seq i = some s →
      s.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb s ∧ ResidentX base pa pb s)
    (lo : i0 ≤ i) (win : InWindowS main s0 seq i0 ret (i+1))
    (ends : SegEnds main s0 seq ks i k a l p) (el : p.regs.PSTATE.EL = 0#2)
    (changed : p.mem ≠ a.mem →
      DataMemoryBacked (seeReset p) ∧
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset p) ∧
      (∀ va, cardRd pa pb va → (Translate.el0ReadByte? (seeReset p) va).isSome →
        IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset p) va) ∧
      ResidentX base pa pb p) :
    DataMemoryBacked (seeReset p) ∧
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset p) ∧
    (∀ va, cardRd pa pb va → (Translate.el0ReadByte? (seeReset p) va).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset p) va) ∧
    ResidentX base pa pb p := by
  by_cases mem : p.mem = a.mem
  · have chain := segEnds_chain allMain view ends
    have prev := (segEnds_positions allMain ends).2.1
    have current : InWindowS main s0 seq i0 ret i :=
      ⟨lo, fun j s start before hs => win.2 j s start (by omega) hs⟩
    have el0 : a.regs.PSTATE.EL = 0#2 := by
      obtain ⟨_, regs⟩ := envChain_regs chain
      rw [regs] at el; exact el
    obtain ⟨entry, resident⟩ := prior a current prev el0
    exact segment_memory_of_eq entry resident chain mem
  · exact changed mem

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
