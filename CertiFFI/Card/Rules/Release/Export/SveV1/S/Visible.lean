/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Call
public import CertiFFI.Card.Execution.Release.Export.ByteStep

public section
open IsaWitness
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]

open IsaWitness.Std.Release
set_option maxHeartbeats 900000

theorem storeVisible {s e t : State} {va : BitVec 64} {c : Cfg}
    {acc : AccessDescriptor} {alt : Alt} {v : BitVec 8} {pa : Nat} {a : Attrs} {g p : Bool}
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true) (rd : acc.read = false)
    (inv : TakenInv s e) (cfg : cfgAt s va = some c)
    (ha : alt ∈ (translate c (memOf e) (accessOf acc true) va).alts)
    (ok : alt.outcome = .ok pa a g p)
    (mem : t.mem = (applyUpdate c.ee e.mem alt.update).insert pa v) :
    el0WritePA? s va = some pa ∧ t.mem.get? pa = some v ∧
    (DescDisjoint s → ∀ q y, el0WritePA? s q = some y → pa ≠ y → t.mem.get? y = e.mem.get? y) := by
  have data : (accessOf acc true).fetch = false := by unfold accessOf; rw [kind]; rfl
  obtain ⟨b, hb, eq⟩ := (takenInv_translate' inv cfg _).2 alt ha pa a g p ok
  have single : okResult (translate c (memOf s) (accessOf acc true) va) = some (pa, b.update) := by
    rcases dataTranslation_cases c (memOf s) _ va data with ⟨d, _, _, _, _, one, _⟩ | bad
    · rw [one, List.mem_singleton] at hb
      subst d
      obtain ⟨out, upd⟩ := b
      change out = _ at eq
      subst out
      unfold okResult
      rw [one]
    · obtain ⟨_, _, fail⟩ := bad b hb
      rw [fail] at eq
      cases eq
  have act : accessOf acc true =
      { fetch := false, read := false, write := true, aligned := true } := by
    unfold accessOf; rw [kind, rd, wr]; rfl
  rw [act] at single
  refine ⟨by simp [el0WritePA?, el0Write?, cfg, single], by simp [mem], ?_⟩
  intro sep q y addr ne
  have away : OutsideLeafWrite alt.update y := by
    intro upd hu j hj
    obtain ⟨_, h, _⟩ := asf.walkUpdateIsFlags _ _ _ _ alt upd ha hu
    rw [(takenInv_translate' inv cfg _).1] at h
    let pw : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts :=
      inferInstance
    by_cases skip : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = true
    · rw [pw.translate_noleaf _ _ _ _ skip] at h
      cases h
    rw [pw.translate_reads _ _ _ _ skip] at h
    intro hit
    apply sep q va c y addr cfg _ _ rfl upd.addr h
    omega
  simpa only [mem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
    beq_iff_eq, ne, ite_false] using asf.applyUpdate_get?_outside c.ee e.mem alt.update y away

end CertiFFI.Card.Rules.Std.SveV1
