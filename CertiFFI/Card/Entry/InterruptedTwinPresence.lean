/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinReady
public import CertiFFI.Card.Entry.InterruptedTwinRights
public import CertiFFI.Card.Entry.InterruptedTwinPlaces

/-! What the all-present witness gives a certificate. Its usable bytes
are readable and have the selected write and execute permissions. The
permissions here are the effective ones after applying WXN. -/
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
  {w x : VA → Bool} {Table : Nat → Prop} {r : Launch} {E : Env} {pc : VA} {wd : BitVec 32}

/-- User-visible guarantees with no choice of physical addresses in the statement. -/
structure Present (F : VA → Prop) (k : LinuxK) (s t : State) (w x : VA → Bool) : Prop where
  regs : t.regs = s.regs
  read : ∀ v, F v → InRange s v false → ∃ p, el0ReadPA? t v = some p ∧ BackedRam t p
  bytes : ∀ v, F v → InRange s v false → userMem t v = Interrupt.content k s v
  write : ∀ v, F v → InRange s v false → (Leak.el0WritePA? t v).isSome = w v
  exec : ∀ v, F v → InRange s v true → (el0FetchPA? t v).isSome = x v

theorem Built.presentOfCopy {G : VA → Prop} (h : Built G k s t Page place w x Table)
    (block : UpperBlocked s) (cover : ∀ v, F v → InRange s v false → Page v)
    (copy : ∀ v, F v → InRange s v false → Interrupt.content k s v = t.mem.get? (place v)) :
    Present F k s t w x := by
  refine ⟨by rw [h.same], fun v hv rv => ⟨place v, (h.read_iff block).mpr ⟨rv, cover v hv rv, rfl⟩,
    h.ram _ (cover v hv rv)⟩, ?_, ?_, ?_⟩
  · intro v hv rv
    have on := cover v hv rv
    have rd : el0ReadPA? t v = some (place v) := (h.read_iff block).mpr ⟨rv, on, rfl⟩
    rw [rawRead h.tables.sep rv.1, rd, copy v hv rv]
    simp only [Option.bind_some, (h.ram v on).2, Bool.false_eq_true, ↓reduceIte]
  · intro v hv rv
    apply Bool.eq_iff_iff.mpr
    rw [Option.isSome_iff_exists]
    exact ⟨fun ⟨_, eq⟩ => ((h.write_iff block).mp eq).2.2.2,
      fun wr => ⟨_, (h.write_iff block).mpr ⟨rv, cover v hv rv, rfl, wr⟩⟩⟩
  · intro v hv rv
    apply Bool.eq_iff_iff.mpr
    rw [Option.isSome_iff_exists]
    have rd : InRange s v false := by
      obtain ⟨lo, c, cfg, ok⟩ := rv
      exact ⟨lo, c, cfg, TwinRead.dataRange lo ok rfl⟩
    exact ⟨fun ⟨_, eq⟩ => ((h.fetch_iff block).mp eq).2.2.2,
      fun ex => ⟨_, (h.fetch_iff block).mpr ⟨rv, cover v hv rd, rfl, ex⟩⟩⟩

/-- At a poised entry the real configuration follows before the first fetch.
No code word is required to be present in real memory. -/
theorem Entry.beforeFetch (e : Entry P k s) (q : Poised s) :
    s.regs.PSTATE.EL = 0#2 ∧ entryConfig r P (MachineProfile s) k s ∧ UpperBlocked s := by
  have facts := e.core.facts
  have controls := MachineProfile.ofEntry (s := s) e.chip e.os e.run e.host.1 e.host.2.1 e.host.2.2
    (facts.get (by simp [claimRows])) (facts.get (by simp [claimRows]))
    (facts.get (by simp [claimRows])) q.next
  refine ⟨controls.1.1, ?_, controls.2.replay.2.2.1⟩
  unfold entryConfig EntryY.Config
  rw [ite_eq_left controls.1.1]
  exact ⟨controls, e.access⟩

/-- The constructor's stronger copy and coverage clauses imply presence. -/
theorem Built.present (h : Built F k s t Page place w x Table) (block : UpperBlocked s) :
    Present F k s t w x := by
  refine h.presentOfCopy block (fun v hv rv => h.covers v hv rv.1) ?_
  intro v hv rv
  obtain ⟨_, mem, real⟩ := h.bytes v hv rv.1
  exact real.trans mem.symm

namespace TwinPlan
open TwinKeys
def writable (c : Cfg) (w : Nat → Bool) (v : VA) : Bool := w (pageNo c v) && !v.getLsbD 55

def executable (c : Cfg) (w x : Nat → Bool) (v : VA) : Bool :=
  (if c.wxn && w (pageNo c v) && x (pageNo c v) then false else x (pageNo c v)) && !v.getLsbD 55

end TwinPlan
end CertiFFI.Card.Entry.Interrupted
end
