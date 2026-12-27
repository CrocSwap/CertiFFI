/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinAccess
public import CertiFFI.Card.Entry.InterruptedTwin

/-! The real start can have missing pages. Only the twin needs the
certificate's start condition. The memory construction is a hypothesis. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Rules.Release.Export KitMem
open OSWitness.Deploy.Execution.Assumptions
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

variable {F P Page : VA → Prop} {k : LinuxK} {s t : State} {place : VA → Nat}
  {w x : VA → Bool} {Table : Nat → Prop} {v : VA} {r : Launch} {E : Env} {pc : VA}

namespace Built

theorem cfg (h : Built F k s t Page place w x Table) (v : VA) : cfgAt t v = cfgAt s v :=
  (congrArg (fun u => cfgAt u v) h.same).trans (remade_cfg s t.mem v)

theorem upper (h : Built F k s t Page place w x Table) (block : UpperBlocked s) : UpperBlocked t :=
  fun v c got => block v c ((h.cfg v).symm.trans got)

/-- A declared byte in data range can be read even if the real start faults there. -/
theorem readAt (h : Built F k s t Page place w x Table) (hv : F v) (low : v.getLsbD 55 = false)
    {c : Cfg} (got : cfgAt s v = some c)
    (ok : c.vaOutOfRange ⟨false, true, false, true⟩ v = false) :
    el0ReadPA? t v = some (place v) := by
  have cf := (h.cfg v).trans got
  obtain ⟨_, _, _, hit, _⟩ := h.hit v c _ low cf (h.covers v hv low) ok (by simp) (by simp)
  simp [el0ReadPA?, cf, okResult, hit]

private theorem noRead (block : UpperBlocked s)
    (miss : ¬ (v.getLsbD 55 = false ∧
      ∃ c, cfgAt s v = some c ∧ c.vaOutOfRange ⟨false, true, false, true⟩ v = false)) :
    userMem s v = none := by
  apply read_none
  cases e : el0ReadPA? s v with
  | none => rfl
  | some p =>
    have low := block.low (.inl e)
    unfold el0ReadPA? at e
    cases cfg : cfgAt s v with
    | none => simp [cfg] at e
    | some c =>
      cases ok : c.vaOutOfRange ⟨false, true, false, true⟩ v with
      | false => exact (miss ⟨low, c, cfg, ok⟩).elim
      | true => simp [cfg, translate, ok, okResult] at e

theorem contentOutside (h : Built F k s t Page place w x Table) (block : UpperBlocked s)
    (miss : ¬ (v.getLsbD 55 = false ∧
      ∃ c, cfgAt s v = some c ∧ c.vaOutOfRange ⟨false, true, false, true⟩ v = false))
    (l : LinuxK) : Interrupt.content l s v = Interrupt.content l t v := by
  apply content_of_raw
  rw [noRead block miss]
  symm
  apply noRead (h.upper block)
  simpa only [h.cfg] using miss

/-- Both sides consult the same Linux store if the address is rejected.
Otherwise the twin supplies the real logical byte from its RAM. -/
theorem content_eq (h : Built F k s t Page place w x Table) (block : UpperBlocked s) (v : VA) (hv : F v) :
    Interrupt.content k s v = Interrupt.content k t v := by
  by_cases domain : v.getLsbD 55 = false ∧
      ∃ c, cfgAt s v = some c ∧ c.vaOutOfRange ⟨false, true, false, true⟩ v = false
  · obtain ⟨low, c, got, ok⟩ := domain
    have rd := h.readAt hv low got ok
    obtain ⟨_, byte, real⟩ := h.bytes v hv low
    have ram := h.ram v (h.covers v hv low)
    exact (real.trans byte.symm).trans (visibleOfRead h.tables.sep low rd ram.2 ram.1).symm
  · exact h.contentOutside block domain k

/-- On a fixed layout, these are exactly the two remaining obligations. -/
theorem twinConditions {G : VA → Prop} {l : LinuxK} (h : Built G l s t Page place w x Table)
    (level : s.regs.PSTATE.EL = 0#2) (real : entryConfig r P (MachineProfile s) k s) :
    Twin r P k t s ↔ EntryY.AccessOK (TagClosed P) k t ∧
      ∀ v, TagClosed P v → Interrupt.content k s v = Interrupt.content k t v := by
  have ctrl := real
  unfold entryConfig EntryY.Config at ctrl
  rw [ite_eq_left level] at ctrl
  have old := ctrl.1.2
  have atZero : t.regs.PSTATE.EL = 0#2 := by rw [h.same]; exact level
  constructor
  · intro twin
    have certified := twin.certified
    unfold entryConfig EntryY.Config at certified
    rw [ite_eq_left atZero] at certified
    exact ⟨certified.2, twin.bytes⟩
  rintro ⟨access, bytes⟩
  refine ⟨?_, bytes, real, ?_⟩
  · rw [h.same]; rfl
  · unfold entryConfig EntryY.Config
    rw [ite_eq_left atZero]
    refine ⟨⟨?_, h.profile old⟩, access⟩
    rw [h.same]
    exact ctrl.1.1

theorem twinOfConfig (h : Built (TagClosed P) k s t Page place w x Table)
    (level : s.regs.PSTATE.EL = 0#2) (real : entryConfig r P (MachineProfile s) k s) :
    Twin r P k t s := by
  apply (h.twinConditions level real).mpr
  unfold entryConfig EntryY.Config at real
  rw [ite_eq_left level] at real
  have block := real.1.2.replay.2.2.1
  exact ⟨h.access (h.upper block), h.content_eq block⟩

/-- Only the certified state has to be ready to execute the first instruction. -/
theorem twin (h : Built (TagClosed P) k s t Page place w x Table)
    (e : Entry P k s) (atPC : At E pc t) : Twin r P k t s := by
  obtain ⟨_, _, _, cursor⟩ := atPC
  have facts := e.core.facts
  have next := cursor.ready.next
  rw [h.same] at next
  have controls := MachineProfile.ofEntry (s := s) e.chip e.os e.run e.host.1 e.host.2.1 e.host.2.2
    (facts.get (by simp [claimRows])) (facts.get (by simp [claimRows]))
    (facts.get (by simp [claimRows])) next
  apply h.twinOfConfig controls.1.1
  unfold entryConfig EntryY.Config
  rw [ite_eq_left controls.1.1]
  exact ⟨controls, e.access⟩

end Built
end CertiFFI.Card.Entry.Interrupted
end
