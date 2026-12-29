/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput
public import CertiFFI.Card.Entry.CallSafety.PlatformPages
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.Claim
public import CertiFFI.Card.Entry.CallSafety.Access

/-! Multi-window writable environment for linked examples with fixed-address program variables
(optionally alongside structs, arrays and a stack window on separate pages). -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false

/-- An `Env` whose writable set is the union of finitely many `[base, base + size)` windows. -/
def multiOutputEnv (bytes : Page) (sites : List Nat) (ret : BitVec 64) (wins : List (Nat × Nat)) : Env :=
  { imageEnv bytes sites ret with
    writes := fun q => ∃ w ∈ wins, w.1 ≤ q.toNat ∧ q.toNat < w.1 + w.2 }

theorem multiOutputSafe {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64}
    {wins : List (Nat × Nat)}
    (ok : valid m bytes sites ret = true)
    (fit : ∀ w ∈ wins, w.1 + w.2 ≤ 2^48)
    (sep : ∀ w ∈ wins, ∀ i ∈ sites, i + 4 ≤ w.1 ∨ w.1 + w.2 ≤ i) :
    (multiOutputEnv bytes sites ret wins).Safe := by
  have h := safe ok
  refine ⟨h.region, h.miss, h.low, ?_⟩
  rintro _ _ ⟨i, hi, rfl, rfl⟩ j hj ⟨y, ⟨w, hw, lo, up⟩, tag⟩
  have hfit := fit w hw
  have vi : i + 4 ≤ 2^48 := by
    have s := List.all_eq_true.mp ok i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at s
    exact s.1.1.1
  have eq : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat = i + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have same := (tagEq_iff_of_lt (by rw [eq]; omega) (by omega)).mp tag
  rw [same] at eq
  have := sep w hw i hi
  omega

theorem multiWriteGrant [d : SynCore.Input] {m : Mapping} {bytes : Page} {sites : List Nat}
    {ret : BitVec 64} {wins : List (Nat × Nat)} {base size a n : Nat} {x : BitVec (n * 8)}
    (entry : BitVec 64)
    (hw : (base, size) ∈ wins)
    (ok : m.outputOK base size = true)
    (rd : ReadOK (state m entry) (Claim.memory (state m entry)) (BitVec.ofNat 64 a) n x)
    (lo : base ≤ a) (hi : a + n ≤ base + size) :
    CertiFFI.Card.Entry.CallSafety.Access.WriteGrant (multiOutputEnv bytes sites ret wins) (state m entry) (BitVec.ofNat 64 a) n := by
  refine ⟨⟨rd.low, rd.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Mapping.outputWindow (d := d) (bytes := bytes) (sites := sites) (ret := ret)
      entry ok (a + j) 1 (by omega) (by omega)).access
  · intro q hq
    obtain ⟨y, hy, tag⟩ := (Mapping.outputWindow (d := d) (bytes := bytes) (sites := sites)
      (ret := ret) entry ok a n lo hi).inW q hq
    exact ⟨y, ⟨(base, size), hw, hy⟩, tag⟩

theorem multiByteBudget [d : SynCore.Input] {m : Mapping} {bytes : Page} {sites : List Nat}
    {ret : BitVec 64} {wins : List (Nat × Nat)} {first capacity base depth : Nat}
    (entry : BitVec 64)
    (hw : (first, capacity) ∈ wins)
    (ok : m.outputOK first capacity = true)
    (inside : first ≤ base ∧ base + depth ≤ first + capacity)
    (aligned : base % 16 = 0 ∧ depth % 16 = 0)
    (bits : stackAligned base depth = true)
    (sp : (state m entry).regs.SP_EL0 = BitVec.ofNat 64 (base + depth)) :
    ByteBudget (multiOutputEnv bytes sites ret wins) (state m entry)
      ((state m entry).regs.SP_EL0 - BitVec.ofNat 64 depth) depth := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := byteBudget (d := d) (bytes := bytes) (sites := sites) (ret := ret)
    entry ok base depth inside aligned bits sp
  refine ⟨⟨h1, h2, h3, h4, h5, ?_⟩, h7⟩
  intro q hq
  obtain ⟨y, ⟨hy1, hy2⟩, tag⟩ := h6 q hq
  exact ⟨y, ⟨(first, capacity), hw, by omega, by omega⟩, tag⟩

end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
