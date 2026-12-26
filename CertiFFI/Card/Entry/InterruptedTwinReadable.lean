/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.InterruptedClaim

/-! The readability field of Built follows from its "only" and "hit" fields.
The proof works with every configuration and needs no assumption about TBI. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
open OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

namespace TwinRead

variable {v : VA} {c : Cfg} {a b : Translate.Access} {m : Translate.PhysMem}

/-- If a lower-half address is in range for any access, it is in data range.
An instruction fetch can check more high bits when TBID is set. -/
theorem dataRange (low : v.getLsbD 55 = false) (ok : c.vaOutOfRange a v = false)
    (data : b.fetch = false) : c.vaOutOfRange b v = false := by
  have le : c.addrTop b ≤ c.addrTop a := by
    simp only [Cfg.addrTop, data, Bool.and_false, Bool.false_eq_true, ite_false]
    split <;> split <;> simp_all
  by_cases lt : c.addrTop b < c.iaBits
  · simp [Cfg.vaOutOfRange, lt]
  have ge : ¬ c.addrTop a < c.iaBits := by omega
  simp only [Cfg.vaOutOfRange, upperHalf, lt, ge, low, Bool.false_eq_true,
    ite_false, bne_eq_false_iff_eq, field] at ok ⊢
  have d : 2 ^ (c.addrTop b + 1 - c.iaBits) ∣ 2 ^ (c.addrTop a + 1 - c.iaBits) :=
    Nat.pow_dvd_pow 2 (by omega)
  rw [← Nat.mod_mod_of_dvd _ d, ok, Nat.zero_mod]

theorem successRange {alt : Alt} {pa : Nat} {attrs : Attrs} {ng gp : Bool}
    (inside : alt ∈ (translate c m a v).alts) (ok : alt.outcome = .ok pa attrs ng gp) :
    c.vaOutOfRange a v = false := by
  cases bad : c.vaOutOfRange a v with
  | false => rfl
  | true =>
    simp only [translate, bad, Bool.or_true, Bool.true_or, ite_true, List.mem_singleton] at inside
    subst alt
    cases ok

/-- To supply Built.readable, apply this to the first projection of "only"
and to "hit" at the same address and configuration. -/
theorem readable {P : Prop} {p : Nat} {w x : Bool}
    (low : v.getLsbD 55 = false)
    (only : ∀ alt ∈ (translate c m a v).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp → P)
    (hit : ∀ b : Translate.Access, P → c.vaOutOfRange b v = false →
      (b.fetch = true → x = true) → (b.fetch = false → b.write = true → w = true) →
        ∃ attrs ng gp, (translate c m b v).alts = [⟨.ok p attrs ng gp, none⟩] ∧ attrs.device = false)
    (reached : ∃ alt ∈ (translate c m a v).alts, ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp)
    (b : Translate.Access) (data : b.fetch = false) (read : b.write = false) :
    ∃ attrs ng gp, (translate c m b v).alts = [⟨.ok p attrs ng gp, none⟩] ∧ attrs.device = false := by
  obtain ⟨alt, mem, pa, attrs, ng, gp, ok⟩ := reached
  exact hit b (only alt mem pa attrs ng gp ok)
    (dataRange low (successRange mem ok) data) (by simp [data]) (by simp [read])

end TwinRead
end CertiFFI.Card.Entry.Interrupted
end
