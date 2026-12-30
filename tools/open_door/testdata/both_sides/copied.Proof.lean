module
public import OpenDoor.copied.Memory
@[expose] public noncomputable section
namespace OpenDoor.copied
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
/-- Writes `o.used` with the first element of `v` (or 0 if `v` is NULL or empty) and `o.limit := 1`. -/
def model (m : Mem) : After :=
  { o := { used := match m.v with
                   | none => 0#64
                   | some y => if y.len = 0#64 then 0#64 else m.d.getD 0 0#64,
           limit := 1#64 } }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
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
end OpenDoor.copied
end
