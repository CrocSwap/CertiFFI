module
public import OpenDoor.get_first.Memory
@[expose] public noncomputable section
namespace OpenDoor.get_first
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- First element of the vector, or 0 if `v` is NULL or empty. -/
def model (m : Mem) : BitVec 64 :=
  match m.v with
  | none => 0#64
  | some y => if y.len = 0#64 then 0#64 else m.d.getD 0 0#64

theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c => by
    cases hv : m0.v with
    | none => exact way0 c hv (by simp [model, hv])
    | some y =>
      by_cases hlen : y.len = 0#64
      · exact way1 c hv hlen (by simp [model, hv, hlen])
      · have h0 : 0 < m0.d.length := by
          rw [c.call.d_count hv]
          cases h : y.len.toNat with
          | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hlen
          | succ _ => omega
        exact way2 c hv hlen (in5 := h0) (result := by simp [model, hv, hlen, List.getD_eq_getElem?_getD, h0])
end OpenDoor.get_first
end
