/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Interface.CT.Placement
public import IsaWitness.ModelIface.Step.Export.CT.Walk
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle

public noncomputable section
open CertiFFI.Card.Rules.Release.CT.Related
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false

variable {l : Layout} {s t : State} {c : Cfg} {va : BitVec 64} {ac : Translate.Access}
variable {es : List Event} {alt : Alt}

theorem Placed.spec (h : Placed l s va c) {p : Nat}
    (hp : p ∈ (translate c (memOf s) ac va).reads) :
    ∀ j : Fin 8, PublicByte l (p + j.val) ∧ BackedRam s (p + j.val) := by
  unfold translate at hp
  split at hp
  · cases hp
  · generalize hw : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = walk at hp
    obtain ⟨reads, res⟩ := walk
    apply h reads res hw p
    cases res with
    | ok x => obtain ⟨level, addr, desc, attrs⟩ := x; exact hp
    | error x => obtain ⟨k, level⟩ := x; exact hp

/-- Both operations of an optional hardware flag update are at the previously read leaf. -/
theorem Placed.log [IsaWitness.ModelIface.ModelFacts.ForArch]
    [sf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    (h : Placed l s va c)
    (ha : alt ∈ (translate c (memOf s) ac va).alts)
    (log : memAccesses es = accessesOf (translate c (memOf s) ac va) alt.update) :
    PublicWalk l s es := by
  intro wr p n hit
  rw [log, accessesOf.eq_def, List.mem_append] at hit
  have transfer : n = 8 ∧ p ∈ (translate c (memOf s) ac va).reads := by
    rcases hit with hit | hit
    · obtain ⟨a, ha, eq⟩ := List.mem_map.mp hit
      cases eq
      exact ⟨rfl, ha⟩
    · cases hu : alt.update with
      | none => rw [hu] at hit; cases hit
      | some u =>
        have leaf := (sf.walkUpdateIsFlags c (memOf s) ac va alt u ha hu).2.1
        rw [hu] at hit
        change (wr, p, n) ∈ [(false, u.addr, 8), (true, u.addr, 8)] at hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with eq | eq <;> cases eq <;> exact ⟨rfl, leaf⟩
  obtain ⟨rfl, read⟩ := transfer
  exact ⟨rfl, fun j hj => h.spec read ⟨j, hj⟩⟩

theorem PublicWalk.agree (h : PublicWalk l s es)
    (mem : ∀ p, PublicByte l p → memOf s p = memOf t p) : ReadsAgree s t es := by
  intro p hp
  obtain ⟨e, he, read⟩ := List.mem_flatMap.mp hp
  cases e with
  | memRead a n va k tag =>
    have hit : (false, a, n) ∈ memAccesses es := List.mem_filterMap.mpr ⟨_, he, rfl⟩
    obtain ⟨i, hi, eq⟩ := List.mem_range'.mp read
    rw [Nat.one_mul] at eq
    exact mem p (eq.symm ▸ ((h false a n hit).2 i hi).1)
  | _ => cases read

theorem Related.agree (h : Related l s t) {p : Nat} (hp : PublicByte l p) :
    memOf s p = memOf t p := by
  unfold memOf
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
    ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h.publicMem p hp]

end CertiFFI.Card.Rules.Release.CT
