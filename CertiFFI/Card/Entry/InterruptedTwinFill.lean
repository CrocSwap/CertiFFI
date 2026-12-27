/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinData
public import CertiFFI.Card.Entry.InterruptedTwinJoin

/-! Start with the page-table constructor for the empty declaration and
replace just the data. Every walk reads the same descriptor bytes, including
walks at addresses outside the declaration and walks that fault. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Rules.Release.Export KitMem
set_option autoImplicit false

variable {k : LinuxK} {s t : State} {Page P : VA → Prop} {place : VA → Nat}
  {w x : VA → Bool} {Table : Nat → Prop} {r : Launch}

/-- Replacing data while preserving table bytes and backing preserves the
layout. The declaration in the new state is empty until its data are checked. -/
theorem Built.replaceData {G : VA → Prop} (h : Built G k s t Page place w x Table)
    (m : Std.ExtHashMap Nat (BitVec 8))
    (tables : ∀ a, Table a → m.get? a = t.mem.get? a)
    (present : ∀ a, (t.mem.get? a).isSome → (m.get? a).isSome) :
    Built (fun _ => False) k s (remade s m) Page place w x Table := by
  have cf (v : VA) : cfgAt (remade s m) v = cfgAt t v := (remade_cfg s m v).trans (h.cfg v).symm
  have walk (v : VA) (c : Cfg) (got : cfgAt t v = some c) (a : Translate.Access) :
      translate c (memOf (remade s m)) a v = translate c (memOf t) a v := by
    apply IsaWitness.Std.Translate.readSetLocal (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch)
    intro d rd i hi
    have eq := tables _ (h.reads v c a got d rd i hi)
    simp only [memOf, remade, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, eq]
  have frame : WalkFrame t (remade s m) :=
    ⟨cf, fun v c got a => by rw [walk v c got a], fun v c got a => by rw [walk v c got a],
      fun v c got a => by rw [walk v c got a], present, fun v c got a e => by rw [walk v c got a]; exact e⟩
  have ram (a : Nat) (old : BackedRam t a) : BackedRam (remade s m) a := ⟨present a old.1, old.2⟩
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_, h.apart, h.alias, fun v on => ram _ (h.ram v on), ?_,
    h.separate, fun a ta => ram a (h.tableRam a ta), h.guard.walk frame, by simp, by simp, by simp, by simp⟩
  · intro v c a low got
    have pre := (cf v).symm.trans got
    rw [walk v c pre a]
    exact h.only v c a low pre
  · intro v c a low got reached b data rd
    have pre := (cf v).symm.trans got
    rw [walk v c pre a] at reached
    rw [walk v c pre b]
    exact h.readable v c a low pre reached b data rd
  · intro v c a low got on range fx wr
    have pre := (cf v).symm.trans got
    rw [walk v c pre a]
    exact h.hit v c a low pre on range fx wr
  · intro v c a got
    have pre := (cf v).symm.trans got
    rw [walk v c pre a]
    exact h.reads v c a pre
  · intro v on
    exact ⟨(h.whole v on).1, fun i hi => ram _ ((h.whole v on).2 i hi)⟩

namespace TwinPlan
open TwinKeys TwinMemory
variable {c : Cfg} {L : Plan c}

def Plan.writeAt (L : Plan c) (v : VA) := L.w (pageNo c v) && !v.getLsbD 55

/-- Effective execute permission includes the write-implies-XN control. -/
def Plan.execAt (L : Plan c) (v : VA) :=
  (if c.wxn && L.w (pageNo c v) && L.x (pageNo c v) then false else L.x (pageNo c v)) && !v.getLsbD 55

/-- Only the configuration and branch target markings matter here.
No declared contents or Linux permissions are requested for this step. -/
theorem fillable (good : L.Good) (g : Geometry c) (o : Open c L.kind) (room : L.Roomy)
    (base : Real (fun _ => False) k s L) :
    Fillable k s (On L) L.place L.writeAt L.execAt L.Table := by
  intro bytes
  have shape := built good g o room base
  let m := full (good.image g bytes) (2 ^ 48)
  have get (a : Nat) : m.get? a =
      if a < 2 ^ 48 then some (good.image g bytes a) else none := full_get _ _ _
  refine ⟨remade s m, shape.replaceData m ?_ ?_, ?_⟩
  · intro a ta
    rw [get, twin_get]
    simp only [Plan.Good.image, ta, ite_true]
  · intro a
    rw [get, twin_get]
    split <;> simp
  · intro v on
    change m.get? (L.place v) = _
    have lt : L.place v < 2 ^ 48 := (room.page _ on.2.1 _ (Nat.mod_lt _ (Nat.two_pow_pos _))).1
    rw [get, ite_eq_left lt, Plan.Good.image, ite_eq_right (shape.apart v on)]

/-- The exact Linux tests for this page-table constructor. They only
mention real-start values, the chosen pages and their effective rights. -/
theorem existsTwin_iff (good : L.Good) (g : Geometry c) (o : Open c L.kind) (room : L.Roomy)
    (base : Real (fun _ => False) k s L)
    (level : s.regs.PSTATE.EL = 0#2) (real : entryConfig r P (MachineProfile s) k s)
    (cover : ∀ v, TagClosed P v → InRange s v false → L.Page (pageNo c v)) :
    (∃ t, Built (fun _ => False) k s t (On L) L.place L.writeAt L.execAt L.Table ∧ Twin r P k t s) ↔
      Rights (TagClosed P) k s L.writeAt L.execAt ∧ Saved (TagClosed P) k s := by
  apply (fillable good g o room base).twin_iff level real
  intro v hv range
  obtain ⟨low, d, got, ok⟩ := id range
  rw [base.cfg v low] at got
  cases got
  exact ⟨low, cover v hv range, range_low o low ok⟩

end TwinPlan
end CertiFFI.Card.Entry.Interrupted
end
