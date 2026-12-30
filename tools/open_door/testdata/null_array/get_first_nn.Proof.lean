module
public import OpenDoor.get_first_nn.Memory
@[expose] public noncomputable section
namespace OpenDoor.get_first_nn
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- First element of the vector, or 0 if empty. -/
def model (m : Mem) : BitVec 64 :=
  if m.v.len = 0#64 then 0#64 else m.d.getD 0 0#64

theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c => by
    by_cases hlen : m0.v.len = 0#64
    · exact way0 c hlen (by simp [model, hlen])
    · have h0 : 0 < m0.d.length := by
        rw [c.call.d_count]
        cases h : m0.v.len.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hlen
        | succ _ => omega
      exact way1 c hlen h0 (by simp [model, hlen, List.getD_eq_getElem?_getD, h0])
end OpenDoor.get_first_nn
end
