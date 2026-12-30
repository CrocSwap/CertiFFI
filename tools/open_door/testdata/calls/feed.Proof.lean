module
public import OpenDoor.feed.Memory
@[expose] public noncomputable section
namespace OpenDoor.feed
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Adds the first number of `d` to `used`, 0 if there is none. -/
def model (m : Mem) (_ : BitVec 64) : After := { c := { m.c with used := m.c.used + m.d.getD 0 0#64 } }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    have hlen := c.d_count
    by_cases h : s.regs.gpr[2] = 0#64
    · have h0 : m0.d.length = 0 := hlen.trans (by rw [h]; rfl)
      exact way0 c h (by rw [model, List.eq_nil_of_length_eq_zero h0]; simp)
    · have hpos : 0 < m0.d.length := by
        have hnz : s.regs.gpr[2].toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
        omega
      exact way1 c h hpos (by simp [model, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos])
end OpenDoor.feed
end
