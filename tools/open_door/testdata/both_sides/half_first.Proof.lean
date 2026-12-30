module
public import OpenDoor.half_first.Memory
public import OpenDoor.split.Proof
public import OpenDoor.get_first.Proof
@[expose] public noncomputable section
namespace OpenDoor.half_first
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- Upper 32 bits of `x` plus the first element of `v` (or 0 if `v` is NULL or empty). -/
def model (m : Mem) (x : BitVec 64) : BitVec 64 :=
  (x >>> (32 : Nat)) +
    match m.v with
    | none => 0#64
    | some y => if y.len = 0#64 then 0#64 else m.d.getD 0 0#64
theorem result : Works code [OpenDoor.split.code, OpenDoor.get_first.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun {_ _ _ m0} c _ =>
    way0 c (call5 c OpenDoor.split.result (way1 c (call8 c OpenDoor.get_first.result (next := way2 c (by
      cases hv : m0.v <;> simp [model, OpenDoor.split.model, OpenDoor.get_first.model, hv])))))
end OpenDoor.half_first
end
