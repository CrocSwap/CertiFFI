/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RecordedFootprint

/-! Compose store footprints against the concrete trace. A child may use an
overlapping output or a slice of its caller's frame. The join needs only
inclusion of these destinations in the caller's private region. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CT0Plan CT0KernelEnv
open OSWitness.Machine IsaWitness.Std
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {P R S : VA → Prop} {a u z : State} {n m : Nat}

theorem StoresIn.mono (h : StoresIn plan E P a n R) (sub : ∀ v, R v → S v) :
    StoresIn plan E P a n S := by
  intro p op d i lt pre hit retired b shape write j hj
  exact sub _ (h p op d i lt pre hit retired b shape write j hj)

theorem StoresIn.empty : StoresIn plan E P a 0 R := by
  intro p op d i lt
  exact (Nat.not_lt_zero i lt).elim

/-- One mapped word suffices for a single step. Non-stores discharge the
last hypothesis by their shape, including BL and RET. -/
theorem StoresIn.one {op : Listing.Op} {align : Nat}
    (placed : plan a.regs._PC = some (op,align))
    (within : ∀ b : CertiFFI.Card.Entry.Access, CertiFFI.Card.Entry.shape op = .memory b →
      b.write = true → ∀ i < b.size, R (b.addr a + BitVec.ofNat 64 i)) :
    StoresIn plan E P a 1 R := by
  intro p other d i lt pre hit _
  obtain rfl : i = 0 := by omega
  cases pre
  rw [placed] at hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
  exact within

theorem dropPrefix (left : Trace n a u) (whole : Trace (n + m) a z) :
    Trace m u z := by
  induction left with
  | zero => simpa using whole
  | succ e _ ih =>
    rw [Nat.succ_add] at whole
    cases whole with
    | succ e' rest =>
      cases userCycle_det e e'
      exact ih rest

theorem StoresIn.append (left : StoresIn plan E P a n R) (run : Trace n a u)
    (right : StoresIn plan E P u m R) : StoresIn plan E P a (n + m) R := by
  intro p op d i lt pre hit retired
  by_cases earlier : i < n
  · exact left p op d i earlier pre hit retired
  have whole : Trace (n + (i - n)) a p.pre := by rwa [Nat.add_sub_of_le (by omega)]
  exact right p op d (i - n) (by omega) (dropPrefix run whole) hit retired

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
end
