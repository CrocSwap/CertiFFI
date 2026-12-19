/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelRunB
public import OSWitness.Machine.Boundary

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.MemModel.Bridge
open OSWitness.Machine
set_option autoImplicit false

/-- Exact ordered suffix including translation events and descriptor writes. -/
def suffix (s t : State) : List Event := t.events.toList.drop s.events.size

structure Logged (s t : State) : Prop where
  reset : (seeReset s).events = s.events
  prefixEq : t.events.toList = s.events.toList ++ suffix s t
  replay : t.mem = replayWrites (suffix s t) s.mem

theorem logged {real : Type} [SailReal real] {s t : State}
    (h : SailCycleV42 real s t) : Logged s t := by
  obtain ⟨d, hp, hm⟩ := (topLevel_readLogged (real := real) ()).1 (seeReset s)
  change __TopLevel (real := real) () (seeReset s) = .ok () t at h
  rw [h] at hp hm
  change t.events.toList = s.events.toList ++ d at hp
  change t.mem = replayWrites d s.mem at hm
  have hd : suffix s t = d := by
    unfold suffix
    rw [hp, ← Array.length_toList (xs := s.events), List.drop_left]
  exact ⟨rfl, hd.symm ▸ hp, by rw [hd]; exact hm⟩

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
