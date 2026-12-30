module
public import OpenDoor.charge_mix.Memory
public import OpenDoor.restart.Proof
@[expose] public noncomputable section
namespace OpenDoor.charge_mix
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- `more` units more. If the limit is reached, the meter starts again at 0 first. The result is `n` and the units used by then. -/
def model (m : Mem) (n : BitVec 64) (more : BitVec 32) : BitVec 64 × Mem :=
  let c := if m.c.limit ≤ m.c.used then { m.c with used := 0, rounds := 0 } else m.c
  (n + (c.used + more).setWidth 64, { m with c := { c with used := c.used + more } })
theorem result : Works code [OpenDoor.restart.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun {_ _ _ m0} c n more => by
    by_cases full : m0.c.limit ≤ m0.c.used
    · exact way0 c full (call15 c OpenDoor.restart.result (way2 c (by
        simp [model, full, OpenDoor.restart.model, BitVec.add_comm])))
    · exact way1 c full (by simp [model, full, BitVec.add_comm])
end OpenDoor.charge_mix
end
