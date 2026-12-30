module
public import OpenDoor.charge.Memory
public import OpenDoor.restart.Proof
@[expose] public noncomputable section
namespace OpenDoor.charge
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- One more unit. If the limit is reached, the meter starts again at 0 first. The result is `n` and the units used by then. -/
def model (m : Mem) (n : BitVec 64) : BitVec 64 × Mem :=
  let c := if m.c.limit ≤ m.c.used then { m.c with used := 0, rounds := 0 } else m.c
  (n + (c.used + 1).setWidth 64, { m with c := { c with used := c.used + 1 } })
theorem result : Works code [OpenDoor.restart.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun {_ _ _ m0} c n => by
    by_cases full : m0.c.limit ≤ m0.c.used
    · exact way0 c full (call14 c OpenDoor.restart.result (way2 c (by simp [model, full, OpenDoor.restart.model])))
    · exact way1 c full (by simp [model, full])
end OpenDoor.charge
end
