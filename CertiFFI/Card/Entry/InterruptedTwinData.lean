/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinRights
public import IsaWitness.ModelIface.Arch.Export.CardArch
public import IsaWitness.ModelIface.Arch.Export.S3Straddle

/-! The bytes that must come from the Linux store. A table layout can be
chosen first. Data may then be assigned by physical address, with no
condition on the store at a byte which the real state can already read. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open OSWitness.Deploy
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false

/-- A real byte without a read mapping is saved by Linux, with the same
value at each declared tag variant that is in data range. -/
def Saved (F : VA → Prop) (k : LinuxK) (s : State) : Prop :=
  ∀ v, F v → InRange s v false → el0ReadPA? s v = none →
    ∃ b, ∀ u, F u → InRange s u false → TagAlias v u → k.stored u = some b

/-- A tag-independent position for each byte, with no other aliases. -/
def Positions (F : VA → Prop) (s : State) (place : VA → Nat) : Prop :=
  ∀ v u, F v → InRange s v false → F u → InRange s u false → (place v = place u ↔ TagAlias v u)

namespace TwinData

variable {F : VA → Prop} {k : LinuxK} {s : State} {place : VA → Nat} {v u : VA}

/-- With TBI off the input range excludes every nonzero tag in the lower half. -/
private theorem untagged {c : Cfg} (bits : c.iaBits ≤ 56) (off : c.tbi = false)
    (low : v.getLsbD 55 = false) (ok : c.vaOutOfRange ⟨false, true, false, true⟩ v = false) :
    v.toNat < 2 ^ 56 := by
  have z : (v.toNat / 2 ^ c.iaBits) % 2 ^ (64 - c.iaBits) = 0 := by
    simp only [Cfg.vaOutOfRange, upperHalf, low, Bool.false_eq_true, ite_false] at ok
    simpa [Cfg.addrTop, off, show ¬ 63 < c.iaBits by omega, field, Nat.shiftRight_eq_div_pow] using ok
  have small : v.toNat / 2 ^ c.iaBits < 2 ^ (64 - c.iaBits) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact v.isLt
  rw [Nat.mod_eq_of_lt small] at z
  have bound := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos c.iaBits)).mp
    (show v.toNat / 2 ^ c.iaBits < 1 by omega)
  rw [Nat.one_mul] at bound
  exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) bits)

/-- This includes a fault on either side. The two addresses need only pass
the range check. They need no translation or permission premise. -/
theorem sameRead (rv : InRange s v false) (ru : InRange s u false) (tag : TagAlias v u) :
    el0ReadPA? s v = el0ReadPA? s u := by
  obtain ⟨lv, c, cfg, ok⟩ := rv
  obtain ⟨lu, d, dg, good⟩ := ru
  have same := Arch.S3Straddle.Facts.cfgAt_sameVARange
    (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) s v u (lu.trans lv.symm)
  rw [same, cfg] at dg
  cases dg
  have bits : c.iaBits ≤ 56 := by
    have := Arch.S3Straddle.Facts.txsz_ge_12 (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) cfg
    unfold Cfg.iaBits
    omega
  cases mode : c.tbi with
  | false =>
    unfold TagAlias at tag
    rw [Nat.mod_eq_of_lt (untagged bits mode lv ok),
        Nat.mod_eq_of_lt (untagged bits mode lu good)] at tag
    rw [BitVec.eq_of_toNat_eq tag]
  | true =>
    have eq := Arch.Export.CardArch.tagInsensitive' c (memOf s) ⟨false, true, false, true⟩ v u bits mode
      (by simp) (by apply BitVec.eq_of_toNat_eq; simpa only [BitVec.toNat_setWidth, TagAlias] using tag)
    simp only [el0ReadPA?, same, cfg, Option.bind_eq_bind, Option.bind_some, eq]

theorem storedOfMiss (k : LinuxK) (miss : el0ReadPA? s v = none) :
    Interrupt.content k s v = k.stored v := by
  change (userMem s v <|> k.stored v) = _
  rw [read_none miss]
  rfl

/-- At one in-range declared address the real logical byte exists and
is shared by the declared aliases. -/
theorem byte (access : EntryY.AccessOK F k s) (saved : Saved F k s)
    (hv : F v) (rv : InRange s v false) :
    ∃ b, ∀ u, F u → InRange s u false → TagAlias v u → Interrupt.content k s u = some b := by
  cases e : el0ReadPA? s v with
  | none =>
    obtain ⟨b, back⟩ := saved v hv rv e
    refine ⟨b, fun u hu ru tag => ?_⟩
    exact (storedOfMiss k ((sameRead rv ru tag).symm.trans e)).trans (back u hu ru tag)
  | some p =>
    obtain ⟨b, mem⟩ := Option.isSome_iff_exists.mp (access.ram v p hv (.inl e)).1.1
    refine ⟨b, fun u hu ru tag => ?_⟩
    have rd := (sameRead rv ru tag).symm.trans e
    exact (access.ram u p hu (.inl rd)).2.1.trans mem

/-- A single physical data function suffices. Conversely any such function
forces the saved-byte condition at the real start. -/
theorem data_iff (access : EntryY.AccessOK F k s) (pos : Positions F s place) :
    (∃ data : Nat → BitVec 8, ∀ v, F v → InRange s v false →
      Interrupt.content k s v = some (data (place v))) ↔ Saved F k s := by
  classical
  constructor
  · rintro ⟨data, copy⟩ v hv rv miss
    refine ⟨data (place v), fun u hu ru tag => ?_⟩
    have no := (sameRead rv ru tag).symm.trans miss
    rw [← storedOfMiss k no, copy u hu ru, (pos v u hv rv hu ru).mpr tag]
  · intro saved
    have supply (a : Nat) : ∃ b, ∀ v, F v → InRange s v false → place v = a →
        Interrupt.content k s v = some b := by
      by_cases used : ∃ u, F u ∧ InRange s u false ∧ place u = a
      · obtain ⟨u, hu, ru, rfl⟩ := used
        obtain ⟨b, all⟩ := byte access saved hu ru
        exact ⟨b, fun v hv rv eq => all v hv rv ((pos u v hu ru hv rv).mp eq.symm)⟩
      · exact ⟨0, fun v hv rv eq => (used ⟨v, hv, rv, eq⟩).elim⟩
    exact ⟨fun a => (supply a).choose, fun v hv rv => (supply (place v)).choose_spec v hv rv rfl⟩

end TwinData

/-- The builder can fill the data of a fixed layout arbitrarily. Its
declaration is empty. In particular its obligations include neither Linux
permissions nor any equation with the contents of the real start. -/
def Fillable (k : LinuxK) (s : State) (Page : VA → Prop) (place : VA → Nat)
    (w x : VA → Bool) (Table : Nat → Prop) : Prop :=
  ∀ data : Nat → BitVec 8, ∃ t, Built (fun _ => False) k s t Page place w x Table ∧
    ∀ v, Page v → t.mem.get? (place v) = some (data (place v))

variable {k : LinuxK} {s : State} {Page P : VA → Prop} {place : VA → Nat}
  {w x : VA → Bool} {Table : Nat → Prop} {r : Launch}

/-- For a layout that covers the declaration and can be filled, these are
exactly the additional conditions on Linux. No certificate or fetch from
the real state is required. -/
theorem Fillable.twin_iff (fill : Fillable k s Page place w x Table)
    (level : s.regs.PSTATE.EL = 0#2) (real : entryConfig r P (MachineProfile s) k s)
    (cover : ∀ v, TagClosed P v → InRange s v false → Page v) :
    (∃ t, Built (fun _ => False) k s t Page place w x Table ∧ Twin r P k t s) ↔
      Rights (TagClosed P) k s w x ∧ Saved (TagClosed P) k s := by
  have entry := real
  unfold entryConfig EntryY.Config at entry
  rw [ite_eq_left level] at entry
  obtain ⟨_, shape, _⟩ := fill (fun _ => 0)
  have pos : Positions (TagClosed P) s place :=
    fun v u hv rv hu ru => shape.alias v u (cover v hv rv) (cover u hu ru)
  have data := TwinData.data_iff entry.2 pos
  constructor
  · rintro ⟨t, h, twin⟩
    obtain ⟨rights, bytes⟩ := (h.twin_iff level real cover).mp twin
    refine ⟨rights, data.mp ⟨fun a => (t.mem.get? a).getD 0, ?_⟩⟩
    intro v hv rv
    obtain ⟨b, eq⟩ := Option.isSome_iff_exists.mp (h.ram v (cover v hv rv)).1
    simp only [bytes v hv rv, eq, Option.getD_some]
  · rintro ⟨rights, saved⟩
    obtain ⟨f, copy⟩ := data.mpr saved
    obtain ⟨t, h, mem⟩ := fill f
    refine ⟨t, h, (h.twin_iff level real cover).mpr ⟨rights, ?_⟩⟩
    exact fun v hv rv => (copy v hv rv).trans (mem v (cover v hv rv)).symm

end CertiFFI.Card.Entry.Interrupted
end
