module
public import OpenDoor.both.Memory
public import OpenDoor.restart.Proof
@[expose] public noncomputable section
namespace OpenDoor.both
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The result is the limit and what was used before. The caller's `used` is 0 afterwards. -/
def model (m : Mem) (_v : BitVec 64) : BitVec 64 × Mem :=
  (m.c.limit + m.c.used, { m with c := { m.c with used := 0 } })
theorem result : Works code [OpenDoor.restart.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun {_ _ _ m0} c v => by
    exact way0 c (call7 c OpenDoor.restart.result (way1 c (call9 c OpenDoor.restart.result (way2 c (by
      simp [model, OpenDoor.restart.model, BitVec.add_comm])))))
end OpenDoor.both
end
