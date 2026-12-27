/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.CT.Backing
public import IsaWitness.Cycle.Interface.StateFacts
import IsaWitness.ModelIface.Arch.Export.UserFetchDraw
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.IgpCongr
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Assumptions.L1CycleStartPremises357S
open IsaWitness.Release.Export.Assumptions.RunPremises
open CertiFFI.Card.Rules.Release.CT.Related
open CertiFFI.Card.Rules.Release.CT.Translation
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.CT IsaWitness.Std.Leak
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

variable {l : Layout} {s t : State} {c : Cfg} {va : BitVec 64} {acc : AccessDescriptor}
variable {ad : AddressDescriptor} {es : List Event} {w : BitVec 32}

/-- The actual physical fetch following this translation reads the installed word,
including when a hardware flag update preceded the read. -/
theorem Translation.linked (h : Translation l s t va acc true 4 c ad es)
    (cfg : cfgAt s va = some c) (kind : accessOf acc true = fetchAccess)
    (aligned : va.toNat % 4 = 0) (installed : fetchWord? s va = some w) :
    Physical t ad 4 acc w := by
  let fw : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts := inferInstance
  obtain ⟨pa, u, b0, b1, b2, b3, ok, off, h0, h1, h2, h3, rfl⟩ :=
    fw.fetchWord_physBytes s va c cfg aligned w installed
  obtain ⟨attrs, ng, gp, alts⟩ := fw.okResult_singleton _ _ _ ok
  obtain ⟨alt, member, agree, mem, _⟩ := h.effect
  rw [kind, alts, List.mem_singleton] at member
  subst alt
  have addr : ad.paddress.address.toNat = pa := agree.2.2.1
  change t.mem = applyUpdate c.ee s.mem u at mem
  rw [← mem, ← addr] at h0 h1 h2 h3
  rw [← addr] at off
  simp only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at off
  exact fun ti => IsaWitness.Std.Translate.Proof.physMemRead4_ok ad acc ti off.1 off.2
    h0 h1 h2 h3

theorem fetchScope {inv : Cycle.InventoryWitnesses}
    (h : CertiFFI.Card.Execution.Assumptions.L1CycleStartPremises357S inv inv s c acc) :
    InScope s s.regs._PC acc c ∧ accessOf acc true = fetchAccess ∧
      acc.acctype = .AccessType_IFETCH := by
  let fc : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts := inferInstance
  obtain ⟨a, _, _, ha, _, fa, _, _⟩ := fc.ifetchAcc_run h.runState.hacc
  subst a
  have scope : InScope s s.regs._PC acc c := by cases h.runState.tr <;> assumption
  have test := congrArg Translate.Access.fetch fa
  refine ⟨scope, fa, ?_⟩
  change (acc.acctype == AccessType.AccessType_IFETCH) = true at test
  rcases scope.kind with k | k | k
  · rw [k] at test; contradiction
  · exact k
  · rw [k] at test; contradiction

theorem Related.fetchAgreement {inv : Cycle.InventoryWitnesses} {d : Cfg}
    {other : AccessDescriptor} (pair : Related l s t)
    (left : CertiFFI.Card.Execution.Assumptions.L1CycleStartPremises357S inv inv s c acc)
    (right : CertiFFI.Card.Execution.Assumptions.L1CycleStartPremises357S inv inv t d other) :
    acc = other := by
  have same : ifetchAcc t = ifetchAcc s := by
    apply IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory.ifetchAcc_of_same_draw (fetchScope left).1
    · rw [← pair.control]
    · exact pair.walkPair.oracle.symm
    · rw [pair.walkPair.occurrences]
  exact Option.some.inj (left.runState.hacc.symm.trans (same.symm.trans right.runState.hacc))

end CertiFFI.Card.Rules.Release.CT
