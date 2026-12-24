/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Process
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.WalkAccess
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Stores
public import CertiFFI.Card.OS.Standard.V1Abi
public import OSWitness.Standard.V1EntryY
public import CertiFFI.Card.Interrupt.PairMem

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness
open ArchWitness CertiFFI.Programs.Signer.Runtime.EntryCard
open Seal Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
open CertiFFI.Card.OS.Standard (userMap_isSome)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

variable {v : VA} {p : Nat}

theorem bootRead (tr : EntryY.translated stateH v p) :
    el0ReadPA? stateH v = some p := by
  rcases tr with h | h | h
  · exact h
  · exact el0ReadPA_of_el0WritePA _ _ h
  have yes : (userMap stateH v).isSome := by rw [userMap_isSome,h]; simp
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp yes
  have view := views (present hm).1 (mapping hm).2.2.1
  rw [view.2.2.1] at h
  split at h
  · exact view.1.trans h
  · contradiction

private theorem bootPresent (h : el0ReadPA? stateH v = some p) : Present v := by
  have yes : (userMap stateH v).isSome := by rw [userMap_isSome,h]; rfl
  obtain ⟨_,hm⟩ := Option.isSome_iff_exists.mp yes
  exact present hm

private theorem permissions {w x : Bool} (lo : Inside(untag v))
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    space.Allows kernel v .read ∧ (w → space.Allows kernel v .write) ∧
    (x → space.Allows kernel v .exec) := by
  obtain ⟨m,hm,_,perm,_⟩ := mappedView lo pc
  obtain ⟨r,hr,a,b,c⟩ := mapWithin v m hm
  rw [perm] at a b c
  exact ⟨⟨r,hr,a rfl⟩,fun h => ⟨r,hr,b h⟩,fun h => ⟨r,hr,c h⟩⟩

private theorem bootMap {w x : Bool} (lo : Inside(untag v))
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    ∃ m, userMap stateH v = some m ∧ m.pa = physAt v ∧ m.attrs.device = false := by
  obtain ⟨c,h,hc,tb⟩ := lowConfig lo
  let t := translate c (memOf stateH) rd v
  have tr : readTranslation stateH v = some t := by
    unfold readTranslation UserTranslation.readTranslation; rw [h]; rfl
  have ok : okAttrs t = some (physAt v,c.attrs rd (pte v).toNat) := by
    unfold okAttrs UserTranslation.okAttrs t
    rw [(translations hc tb lo pc rd).2.2]
    rfl
  apply mapOfReadAttrs ⟨t,tr,ok⟩
  have f := facts hc lo pc
  simp [Cfg.attrs,f.idx,hc.mair,Attrs.device]

private theorem bootRam (h : Present v) : BackedRam stateH (physAt v) := by
  apply backed
  have low := h.1
  refine .inr ⟨vpn v,by have := placeOf low; unfold vpn; omega,by rw [Nat.mul_comm]; exact h.2,
    Δ(untag v) % 4096,by omega,?_⟩
  have := placeOf low
  unfold vpn physAt
  omega

/-- This state implements the Linux region permissions and physical
address constraints for every translated byte, including tagged aliases. -/
theorem bootAccess {F : VA → Prop} : EntryY.AccessOK F kernel stateH := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro v p _ rd
    have hp := bootPresent rd
    obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp hp.2
    rw [(readPA rd).1]
    exact ⟨(permissions hp.1 pc).1,(views hp.1 pc).2.2.2⟩
  · intro v p _ fetch
    have hp := bootPresent (bootRead (v := v) (p := p) (.inr (.inr fetch)))
    obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp hp.2
    rw [(views hp.1 pc).2.2.1] at fetch
    apply (permissions hp.1 pc).2.2
    cases x <;> simp_all only [Bool.false_eq_true,↓reduceIte,reduceCtorEq]
  · intro v p _ write
    have hp := bootPresent (el0ReadPA_of_el0WritePA _ _ write)
    obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp hp.2
    unfold Leak.el0WritePA? at write
    rw [(views hp.1 pc).2.1] at write
    apply (permissions hp.1 pc).2.1
    cases w <;> simp_all only [Bool.false_eq_true,↓reduceIte,Option.map_none,reduceCtorEq]
  · intro v p _ tr
    have rd := bootRead tr
    have hp := bootPresent rd
    obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp hp.2
    rw [(readPA rd).1]
    exact ⟨bootRam hp,logicalOfRead (views hp.1 pc).2.2.2 (bootRam hp),bootMap hp.1 pc⟩
  · intro v w p _ write _ tr
    exact physInj (readPA (el0ReadPA_of_el0WritePA _ _ write)).2 (readPA (bootRead tr)).2
      ((readPA (el0ReadPA_of_el0WritePA _ _ write)).1.symm.trans (readPA (bootRead tr)).1)
  · intro v w p q _ tag a b
    rw [(readPA (bootRead a)).1,(readPA (bootRead b)).1]
    have t : untag v = untag w := tag
    unfold physAt; rw [t]
  · intro v p _ tr y c cfg a d hd i hi
    have := belowTables (bootRead tr)
    have := (reads cfg a d hd).1
    omega

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
