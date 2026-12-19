/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Interface.RunB7
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecRun

/-!
# Option B Stage 2 (B7a): Flag-Only Descriptor Side Condition (`TCR_EL1.HA`)

Refines `Bridge.Side` for GB10 Linux where hardware Access Flag (`TCR_EL1.HA = 1`) is enabled and
the kernel ages AF on resident pages mid-run (`docs/memmodel/O-LINUX-B-PATH.md` Risk 6,
`GB10-C2-LEDGER` §5).

* `SideFlagsOnly cls descAddrs m1 m2 es`: instruction fetches (`AK_ifetch`) and non-descriptor
  reads still agree byte-for-byte (`m1.get? = m2.get?`), explicit classified reads are backed in
  both memories, and translation-table walk reads (`AK_ttw`) at `descAddrs` are backed in both
  memories and agree modulo AF (bit 10 = byte 1 bit 2) and AP[2]/DBM (bit 7 = byte 0 bit 7)
  (`Conformance.FlagsOnlyByte`, matching `IsaWitness.Std.Translate.FlagsOnly`).
* `MemFlagsOnlyAt descAddrs m1 m2`: whole-memory relation giving exact byte equality outside
  `descAddrs` and `FlagsOnlyByte` (little-endian `SCTLR_EL1.EE = 0`) on `descAddrs`, preserved by
  `applyEvent` (`memFlagsOnlyAt_applyEvent`). Combined with a separate `ReadDescDisjoint`-style
  disjointness hypothesis `hdisj` on `AK_ifetch` and non-TTW unclassified reads (classified
  explicit reads obtain their values from `obs_chain`, so `hdisj` is `True` for them), it implies
  `SideFlagsOnly` (`sideFlagsOnly_of_memFlagsOnlyAt`).
* `eq_of_flagsOnlyByte_flagEq`: when AF/DBM bits also agree on walked descriptor bytes,
  `FlagsOnlyByte` collapses to exact byte equality.
-/

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false
@[expose] public section

theorem flagsOnlyByte_refl (off : Nat) (b : BitVec 8) :
    Conformance.FlagsOnlyByte off b b := by
  unfold Conformance.FlagsOnlyByte
  split <;> first | (intro _ _; rfl) | rfl

theorem flagsOnlyByte_symm {off : Nat} {b1 b2 : BitVec 8}
    (h : Conformance.FlagsOnlyByte off b1 b2) :
    Conformance.FlagsOnlyByte off b2 b1 := by
  unfold Conformance.FlagsOnlyByte at h ⊢
  split at h <;> first | (intro k hk; exact (h k hk).symm) | exact h.symm

theorem flagsOnlyByte_trans {off : Nat} {b1 b2 b3 : BitVec 8}
    (h12 : Conformance.FlagsOnlyByte off b1 b2) (h23 : Conformance.FlagsOnlyByte off b2 b3) :
    Conformance.FlagsOnlyByte off b1 b3 := by
  unfold Conformance.FlagsOnlyByte at h12 h23 ⊢
  cases hmod : off % 8 with
  | zero =>
    rw [hmod] at h12 h23
    intro k hk; exact (h23 k hk).trans (h12 k hk)
  | succ m =>
    cases m with
    | zero =>
      rw [hmod] at h12 h23
      intro k hk; exact (h23 k hk).trans (h12 k hk)
    | succ _ =>
      rw [hmod] at h12 h23
      exact h23.trans h12

/-- Byte-level `FlagsOnlyByte` collapses to exact equality once the AF/DBM flag bit agrees. -/
theorem eq_of_flagsOnlyByte_flagEq {off : Nat} {b1 b2 : BitVec 8}
    (h : Conformance.FlagsOnlyByte off b1 b2)
    (hflag : match off % 8 with
      | 0 => b2.toNat.testBit 7 = b1.toNat.testBit 7
      | 1 => b2.toNat.testBit 2 = b1.toNat.testBit 2
      | _ => True) :
    b1 = b2 := by
  unfold Conformance.FlagsOnlyByte at h
  cases hmod : off % 8 with
  | zero =>
    rw [hmod] at h hflag
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k = 7
    · subst hk; exact hflag.symm
    · exact (h k hk).symm
  | succ m =>
    cases m with
    | zero =>
      rw [hmod] at h hflag
      apply BitVec.eq_of_toNat_eq
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k = 2
      · subst hk; exact hflag.symm
      · exact (h k hk).symm
    | succ _ =>
      rw [hmod] at h
      exact h.symm

/-- Side condition refined for GB10 `TCR_EL1.HA` flag-only env descriptor writes:
* instruction fetches (`AK_ifetch`) agree byte-for-byte;
* translation-table walk reads (`AK_ttw`) at `descAddrs` are backed in both memories and agree
  modulo AF (bit 10) / AP[2]-DBM (bit 7) (`FlagsOnlyByte`), and agree byte-for-byte outside
  `descAddrs`;
* classified explicit reads are backed in both memories;
* other unclassified reads agree byte-for-byte. -/
def SideFlagsOnly (cls : AccCls) (descAddrs : Nat → Prop) :
    Mem → Mem → List Sail.ConcurrencyInterfaceV1.Event → Prop
  | _, _, [] => True
  | m1, m2, e :: es =>
    (match e with
      | .memRead pa n _ (.AK_ifetch _) _ =>
          ∀ i, i < n → m1.get? (pa + i) = m2.get? (pa + i)
      | .memRead pa n _ (.AK_ttw _) _ =>
          ∀ i, i < n →
            (descAddrs (pa + i) →
              ∃ b1 b2, m1.get? (pa + i) = some b1 ∧ m2.get? (pa + i) = some b2 ∧
                Conformance.FlagsOnlyByte ((pa + i) % 8) b1 b2) ∧
            (¬ descAddrs (pa + i) → m1.get? (pa + i) = m2.get? (pa + i))
      | .memRead pa n _ kd _ =>
          if (cls kd).isSome then
            ∀ i, i < n → (m1.get? (pa + i)).isSome ∧ (m2.get? (pa + i)).isSome
          else
            ∀ i, i < n → m1.get? (pa + i) = m2.get? (pa + i)
      | _ => True) ∧ SideFlagsOnly cls descAddrs (applyEvent m1 e) (applyEvent m2 e) es

/-- Two memories agree byte-for-byte outside `descAddrs` and differ at
most in AF/DBM flag bits on `descAddrs` (`FlagsOnlyByte` style). -/
def MemFlagsOnlyAt (descAddrs : Nat → Prop) (m1 m2 : Mem) : Prop :=
  (∀ pa, ¬ descAddrs pa → m1.get? pa = m2.get? pa) ∧
  (∀ pa, descAddrs pa →
    ∃ b1 b2, m1.get? pa = some b1 ∧ m2.get? pa = some b2 ∧
      Conformance.FlagsOnlyByte (pa % 8) b1 b2)

private theorem memFlagsOnlyAt_foldl_insert {descAddrs : Nat → Prop} {m1 m2 : Mem}
    (h : MemFlagsOnlyAt descAddrs m1 m2) (ps : List (Nat × BitVec 8)) :
    MemFlagsOnlyAt descAddrs
      (ps.foldl (fun m p => m.insert p.1 p.2) m1)
      (ps.foldl (fun m p => m.insert p.1 p.2) m2) := by
  induction ps generalizing m1 m2 with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    constructor
    · intro a ha
      by_cases heq : a = p.1
      · subst heq; simp
      · simp [Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm heq]; exact h.1 a ha
    · intro a ha
      by_cases heq : a = p.1
      · subst heq; exact ⟨p.2, p.2, by simp, by simp, flagsOnlyByte_refl _ _⟩
      · simpa [Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm heq] using h.2 a ha

/-- `applyEvent` writes the exact same bytes to both memories, so `MemFlagsOnlyAt` is preserved. -/
theorem memFlagsOnlyAt_applyEvent {descAddrs : Nat → Prop} {m1 m2 : Mem}
    (h : MemFlagsOnlyAt descAddrs m1 m2) (e : Sail.ConcurrencyInterfaceV1.Event) :
    MemFlagsOnlyAt descAddrs (applyEvent m1 e) (applyEvent m2 e) := by
  cases e with
  | memWrite pa n _ _ val _ =>
    cases val with
    | none => exact h
    | some v => exact memFlagsOnlyAt_foldl_insert h (writeList pa n v)
  | _ => exact h

private theorem isSome_foldl_insert (ps : List (Nat × BitVec 8)) (m : Mem) (a : Nat)
    (ha : (m.get? a).isSome = true) :
    ((ps.foldl (fun m p => m.insert p.1 p.2) m).get? a).isSome = true := by
  induction ps generalizing m with
  | nil => exact ha
  | cons p ps ih =>
    apply ih
    by_cases heq : a = p.1
    · subst heq; simp
    · simp [Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm heq]
      exact Std.ExtHashMap.isSome_getElem?_iff_mem.1 ha

private theorem isSome_applyEvent (m : Mem) (e : Sail.ConcurrencyInterfaceV1.Event) (a : Nat)
    (ha : (m.get? a).isSome = true) :
    ((applyEvent m e).get? a).isSome = true := by
  cases e with
  | memWrite pa n _ _ val _ =>
    cases val with
    | none => exact ha
    | some v => exact isSome_foldl_insert (writeList pa n v) m a ha
  | _ => exact ha

/-- Whole-memory `MemFlagsOnlyAt` + `ReadDescDisjoint`-style disjointness of `AK_ifetch` and
non-TTW unclassified reads from `descAddrs` + backing on classified reads implies
`SideFlagsOnly`. -/
theorem sideFlagsOnly_of_memFlagsOnlyAt (cls : AccCls) (descAddrs : Nat → Prop)
    {m1 m2 : Mem} (es : List Sail.ConcurrencyInterfaceV1.Event)
    (hm : MemFlagsOnlyAt descAddrs m1 m2)
    (hdisj : ∀ e ∈ es, match e with
      | .memRead pa n _ (.AK_ifetch _) _ => ∀ i, i < n → ¬ descAddrs (pa + i)
      | .memRead _ _ _ (.AK_ttw _) _ => True
      | .memRead pa n _ kd _ =>
          if (cls kd).isSome then True else ∀ i, i < n → ¬ descAddrs (pa + i)
      | _ => True)
    (hback : ∀ e ∈ es, match e with
      | .memRead pa n _ kd _ =>
          if (cls kd).isSome then ∀ i, i < n → (m1.get? (pa + i)).isSome else True
      | _ => True) :
    SideFlagsOnly cls descAddrs m1 m2 es := by
  induction es generalizing m1 m2 with
  | nil => trivial
  | cons e es ih =>
    have hd0 := hdisj e (List.mem_cons_self ..)
    have hb0 := hback e (List.mem_cons_self ..)
    constructor
    · cases e with
      | memRead pa n va kd tag =>
        cases kd with
        | AK_ifetch t =>
          intro i hi
          exact hm.1 (pa + i) (hd0 i hi)
        | AK_ttw t =>
          intro i hi
          exact ⟨fun hda => hm.2 (pa + i) hda, fun hda => hm.1 (pa + i) hda⟩
        | _ =>
          dsimp only at hd0 hb0 ⊢
          split
          · rename_i hsome
            simp only [hsome] at hb0
            intro i hi
            have h1 := hb0 i hi
            refine ⟨h1, ?_⟩
            by_cases hda : descAddrs (pa + i)
            · rcases hm.2 (pa + i) hda with ⟨_, b2, _, hb2, _⟩
              rw [hb2]; rfl
            · rw [← hm.1 (pa + i) hda]; exact h1
          · rename_i hnone
            simp only [hnone] at hd0
            intro i hi
            exact hm.1 (pa + i) (hd0 i hi)
      | _ => trivial
    · apply ih (memFlagsOnlyAt_applyEvent hm e)
      · intro e' he'; exact hdisj e' (List.mem_cons_of_mem e he')
      · intro e' he'
        have hb' := hback e' (List.mem_cons_of_mem e he')
        cases e' with
        | memRead pa n va kd tag =>
          dsimp only at hb' ⊢
          split
          · rename_i hsome
            simp only [hsome] at hb'
            intro i hi
            exact isSome_applyEvent m1 e (pa + i) (hb' i hi)
          · trivial
        | _ => trivial

end
end CertiFFI.Card.Rules.Std.MemModel.Bridge
