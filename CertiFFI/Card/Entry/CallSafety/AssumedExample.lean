/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksWith
public import CertiFFI.Card.Entry.CallSafety.MemoryValues

/-! The conditions of `CertifiedWith` that speak of assumed functions, in a form that the kernel computes. Only for the files that `memory --example` writes. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim (arg reg)
set_option autoImplicit false

/-- The four bytes from `p` on lie before or behind `c`, and nothing goes over the end of the addresses. -/
def farFrom (p : BitVec 64) (c : Area) : Bool :=
  decide (p.toNat + 4 ≤ c.start.toNat ∧ c.start.toNat + c.size ≤ 2^64 ∨ c.start.toNat + c.size ≤ p.toNat ∧ p.toNat + 4 ≤ 2^64)
theorem farFrom.no {p : BitVec 64} {c : Area} (h : farFrom p c = true) : ∀ i < 4, ¬ bytes c.start c.size (p + BitVec.ofNat 64 i) := by
  rintro i hi ⟨k, hk, e⟩
  have h := of_decide_eq_true h
  have e := congrArg BitVec.toNat e
  have := c.start.isLt
  have := p.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
  omega
theorem LeavesRoom.of {assumed : List Assumed} {base ret : BitVec 64} {E : Env} {all : List Area} (far : E.ret = ret)
    (h : (assumed.all fun a => a.start base != ret && all.all (farFrom (a.start base))) = true) : LeavesRoom assumed base E all := by
  intro a ma
  have h := List.all_eq_true.1 h a ma
  simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
  exact ⟨by rw [far]; exact h.1, fun c mc => farFrom.no (h.2 c mc)⟩
/-- All calls are in `f` itself. -/
theorem SitesInside.of {base : BitVec 64} {assumed : List Assumed} {f : Code} {reaches : List Code}
    (h : ∀ a ∈ assumed, ∀ d ∈ a.sites, (d - (Layout.pc f.pc f.text 0).toNat) / 4 + 1 < f.text.count ∧
      base + BitVec.ofNat 64 d = Layout.pc f.pc f.text ((d - (Layout.pc f.pc f.text 0).toNat) / 4)) : SitesInside base assumed (f :: reaches) :=
  fun a ma d md => ⟨f, List.mem_cons_self, _, h a ma d md⟩
theorem Assumed.SameArguments.arg {a : Assumed} {s t : State} (h : a.SameArguments s t) (r b : Nat) (hr : r < 31) (hb : b ≤ 64)
    (m : (⟨r, 0, b, []⟩ : RegBits) ∈ a.inputs) : Claim.arg b s r = Claim.arg b t r := by
  have e := h.1 _ m
  rw [arg_low s r hr hb, arg_low t r hr hb, BitVec.setWidth_eq_extractLsb' hb, BitVec.setWidth_eq_extractLsb' hb]
  simpa [Claim.reg, hr] using e
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
