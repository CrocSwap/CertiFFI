/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.Contract
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvQuiet

public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardClosedDefs

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)

/-- B32 needs the last byte at +15, not just the start of the registration. -/
theorem rseq_byte_bound {area : VA} (endByte : area.toNat + 15 < 2 ^ 55)
    {i : Nat} (hi : i < 8) :
    (area + 8#64 + BitVec.ofNat 64 i).getLsbD 55 = false ∧
    (area + 8#64 + BitVec.ofNat 64 i).toNat < 2 ^ 56 := by
  have h : (area + 8#64 + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [← BitVec.testBit_toNat]
  exact ⟨Nat.testBit_lt_two_pow h, Nat.lt_trans h (by decide)⟩

/-- Raw exclusion is enough only after bounding both sides of TagAlias.
The last kernel field ends at +27, past the cs word. -/
theorem rseq_exclusion {area v : VA} (endByte : area.toNat + 15 < 2 ^ 55)
    (untagged : v.toNat < 2 ^ 56)
    (raw : ¬ InBuffers (linuxRseq area).kernelFields v) :
    ¬ InBuffersT (linuxRseq area).kernelFields v := by
  rintro ⟨w, hw, alias⟩
  have low : w.toNat < 2 ^ 56 := by
    obtain ⟨b, hb, i, hi, rfl⟩ := hw
    simp only [linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.toNat_add, BitVec.toNat_ofNat] at hi ⊢ <;> omega
  unfold TagAlias at alias
  rw [Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt untagged] at alias
  exact raw (BitVec.eq_of_toNat_eq alias ▸ hw)

/-- K3–5. Use the actual tag-closed signer footprint and bind each registration
to the launch record. No upper bound on tagged F is assumed. All inputs refer to the same pre-action entry. -/
theorem quiet_of_entry {r : LaunchRecord} {vvar : VA} {L : Launcher} {W : WinSpec} {tid : Nat}
    {k : LinuxK} {s : State} (entry : Admissible vvar L W tid k s)
    (extent : ∀ a, k.rseqReg tid = some a → a.1.toNat + 15 < 2 ^ 55)
    (foot : ∀ v, W.F (userSide s) v → SignerFootprint r v)
    (area : ∀ a, k.rseqReg tid = some a → a.1 = r.rseqArea)
    (vlow : ∀ w, VvarByte k w → w.toNat < 2 ^ 56)
    (sep : ∀ a, k.rseqReg tid = some a → ∀ i < 8,
      ¬ VvarByte k (a.1 + 8#64 + BitVec.ofNat 64 i) ∧
      ¬ k.syncSet (a.1 + 8#64 + BitVec.ofNat 64 i) ∧
      ∀ t, t ≠ tid → k.owner (a.1 + 8#64 + BitVec.ofNat 64 i) ≠ some t) :
    LinuxQuiet tid (W.F (userSide s)) k (userSide s) ∧ RseqCsIsolated tid k := by
  refine ⟨⟨entry.sealed.handlers, entry.sealed.single, ?_, ?_, entry.noLazy⟩,
    rseqCsIsolated_of_low vlow (fun a ha _ hi => (rseq_byte_bound (extent a ha) hi).2) sep⟩
  · intro a ha
    refine ⟨entry.rseqCsClear a ha, ?_⟩
    rintro v hv ⟨w, hw, alias⟩
    rw [area a ha] at hw
    exact (foot v hv).2.2 ⟨w, alias, hw⟩
  · exact fun a ha _ hi => (rseq_byte_bound (extent a ha) hi).1

/-- At 2^55 - 15 the final cs byte crosses the boundary. -/
theorem crossing_registration (tid : Nat) (F : VA → Prop) (u : UserSide) :
    let area := BitVec.ofNat 64 (2 ^ 55 - 15)
    (∀ i < 8, (area + 8#64 + BitVec.ofNat 64 i).toNat < 2 ^ 56) ∧
    ¬ LinuxQuiet tid F (v1QuietK tid area) u := by
  dsimp only
  refine ⟨by decide, fun h => ?_⟩
  have bad := h.low (BitVec.ofNat 64 (2 ^ 55 - 15), 32, 0#32) (by simp [v1QuietK]) 7 (by decide)
  exact (by decide : (BitVec.ofNat 64 (2 ^ 55 - 15) + 8#64 +
    BitVec.ofNat 64 7).getLsbD 55 ≠ false) bad

theorem tagged_footprint :
    let tagged := BitVec.ofNat 64 (2 ^ 56 + 8)
    tagged.getLsbD 55 = false ∧ ¬ InBuffers (linuxRseq 0).kernelFields tagged ∧
    InBuffersT (linuxRseq 0).kernelFields tagged := by
  refine ⟨by decide, ?_, ⟨8, ⟨⟨8, 8⟩, by simp [linuxRseq], 0, by decide, rfl⟩, ?_⟩⟩
  · rintro ⟨b, hb, i, hi, eq⟩
    simp only [linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
    have he := congrArg BitVec.toNat eq
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.toNat_add, BitVec.toNat_ofNat] at hi he <;> omega
  · unfold TagAlias
    decide

/-- Raw separation from every vvar byte can hold even when the first cs
byte has a vvar alias. The two instantiations drop one numeric bound each. -/
theorem vvar_counterexample {area w : VA}
    (raw : ∀ i < 8, w ≠ area + 8#64 + BitVec.ofNat 64 i)
    (alias : TagAlias w (area + 8#64)) :
    ∃ k : LinuxK, k.rseqReg 1 = some (area, 32, 0#32) ∧
      (∀ v, VvarByte k v ↔ v = w) ∧
      (∀ i < 8, ¬ VvarByte k (area + 8#64 + BitVec.ofNat 64 i)) ∧
      ¬ RseqCsIsolated 1 k := by
  let reg : Region := ⟨⟨true, false, false⟩, .vvar⟩
  let k := { v1QuietK 1 area with regions := fun v => if v = w then some reg else none }
  have hv : ∀ v, VvarByte k v ↔ v = w := by
    intro v
    by_cases h : v = w
    · exact ⟨fun _ => h, fun _ => ⟨reg, by simp [k, h], .inl rfl, rfl⟩⟩
    · simp [VvarByte, k, h]
  refine ⟨k, rfl, hv, fun i hi h => raw i hi ((hv _).mp h).symm, ?_⟩
  intro h
  apply (h (area, 32, 0#32) rfl 0 (by decide)).1 w ((hv w).mpr rfl)
  simpa using alias

theorem both_alias_directions :
    (∃ k : LinuxK, k.rseqReg 1 = some (0, 32, 0#32) ∧
      (∀ v, VvarByte k v ↔ v = BitVec.ofNat 64 (2 ^ 56 + 8)) ∧
      (∀ i < 8, ¬ VvarByte k (0#64 + 8#64 + BitVec.ofNat 64 i)) ∧
      ¬ RseqCsIsolated 1 k) ∧
    (∃ k : LinuxK, k.rseqReg 1 = some (BitVec.ofNat 64 (2 ^ 56), 32, 0#32) ∧
      (∀ v, VvarByte k v ↔ v = 8) ∧
      (∀ i < 8, ¬ VvarByte k (BitVec.ofNat 64 (2 ^ 56) + 8#64 + BitVec.ofNat 64 i)) ∧
      ¬ RseqCsIsolated 1 k) :=
  ⟨vvar_counterexample (by decide) (by unfold TagAlias; decide),
    vvar_counterexample (by decide) (by unfold TagAlias; decide)⟩

end CertiFFI.Programs.Signer.Runtime.T3
