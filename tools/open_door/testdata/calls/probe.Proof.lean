module
public import OpenDoor.probe.Memory
public import OpenDoor.sample.Proof
@[expose] public noncomputable section
namespace OpenDoor.probe
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- If the low 8 bits of `ok` are not 0, `used` is `v` afterwards. The result is the low 16 bits of `u`. -/
def model (m : Mem) (v u ok : BitVec 32) : BitVec 64 × Mem :=
  ((u.setWidth 16).setWidth 64,
    if ok.setWidth 8 = (0 : BitVec 8) then m else { m with c := { m.c with used := v.setWidth 64 } })
theorem result : Works code [OpenDoor.sample.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun c _ _ x3 => by
    refine way0 c (call5 c OpenDoor.sample.result ?_)
    by_cases h : (BitVec.setWidth 32 x3).setWidth 8 = (0 : BitVec 8)
    · exact way1 c h (by dsimp only [model, OpenDoor.sample.model]; split; rfl; contradiction)
    · exact way2 c h (by dsimp only [model, OpenDoor.sample.model]; split; contradiction; rfl)
end OpenDoor.probe
end
