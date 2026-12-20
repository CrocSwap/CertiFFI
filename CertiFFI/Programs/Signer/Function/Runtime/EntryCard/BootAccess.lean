/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Join
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Stores
public import CertiFFI.Card.OS.Standard.V1Abi
public import OSWitness.Standard.V1EntryY
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Export

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence.Join
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
open CertiFFI.Card.OS.Standard (userMap_isSome)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

variable {bt : Boot} {v : VA} {p : Nat}

theorem bootRead (tr : EntryY.translated (stateOf bt) v p) :
    el0ReadPA? (stateOf bt) v = some p := by
  rcases tr with h | h | h
  · exact h
  · exact el0ReadPA_of_el0WritePA _ _ h
  have yes : (userMap (stateOf bt) v).isSome := by rw [userMap_isSome,h]; simp
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp yes
  have view := views (bt := bt) (present hm).1 (mapping hm).2.2.1
  rw [view.2.2.1] at h
  split at h
  · exact view.1.trans h
  · contradiction

private theorem bootPresent (h : el0ReadPA? (stateOf bt) v = some p) : Present v := by
  have yes : (userMap (stateOf bt) v).isSome := by rw [userMap_isSome,h]; rfl
  obtain ⟨_,hm⟩ := Option.isSome_iff_exists.mp yes
  exact present hm

private theorem permissions {w x : Bool} (lo : untag v < 2^31)
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    space.Allows kernel v .read ∧ (w → space.Allows kernel v .write) ∧
    (x → space.Allows kernel v .exec) := by
  obtain ⟨m,hm,_,perm,_⟩ := mappedView (bt := .seal) lo pc
  obtain ⟨r,hr,a,b,c⟩ := mapWithin v m hm
  rw [perm] at a b c
  exact ⟨⟨r,hr,a rfl⟩,fun h => ⟨r,hr,b h⟩,fun h => ⟨r,hr,c h⟩⟩

theorem mapOfReadAttrs {s : State} {a : Attrs}
    (h : ∃ t, readTranslation s v = some t ∧ okAttrs t = some (p,a))
    (dev : a.device = false) :
    ∃ m, userMap s v = some m ∧ m.pa = p ∧ m.attrs.device = false := by
  obtain ⟨t,r,e⟩ := h
  have retained : (some t).filter (fun u => (okAttrs u).isSome) = some t := by simp [e]
  unfold userMap
  rw [r,retained]
  simp [e,dev]

private theorem bootMap {w x : Bool} (lo : untag v < 2^31)
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    ∃ m, userMap (stateOf bt) v = some m ∧ m.pa = physAt v ∧ m.attrs.device = false := by
  obtain ⟨c,h,hc,tb⟩ := lowConfig (bt := bt) lo
  let t := translate c (memOf (stateOf bt)) rd v
  have tr : readTranslation (stateOf bt) v = some t := by
    unfold readTranslation UserTranslation.readTranslation; rw [h]; rfl
  have ok : okAttrs t = some (physAt v,c.attrs rd (pte v).toNat) := by
    unfold okAttrs UserTranslation.okAttrs t
    rw [(translations (bt := bt) hc tb lo pc rd).2.2]
    rfl
  apply mapOfReadAttrs ⟨t,tr,ok⟩
  have f := facts hc lo pc
  simp [Cfg.attrs,f.idx,hc.mair,Attrs.device]

private theorem bootRam (h : Present v) : BackedRam (stateOf bt) (physAt v) := by
  apply backed
  have low := h.1
  refine .inr ⟨vpn v,by unfold vpn; omega,by rw [Nat.mul_comm]; exact h.2,
    untag v % 4096,by omega,?_⟩
  unfold vpn physAt
  omega

theorem logicalOfRead {s : State} {k : LinuxK} (h : userMem s v = s.mem.get? p)
    (ram : BackedRam s p) : EntryY.logicalByte k s v = s.mem.get? p := by
  change (userMem s v <|> space.stored k v) = _
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp ram.1
  rw [h,e]; rfl

/-- Both concrete boots implement the Linux region permissions and physical
address constraints for every translated byte, including tagged aliases. -/
theorem bootAccess {F : VA → Prop} : EntryY.AccessOK F kernel (stateOf bt) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro v p _ rd
    have hp := bootPresent rd
    obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp hp.2
    rw [(readPA rd).1]
    exact ⟨(permissions hp.1 pc).1,(views hp.1 pc).2.2.2⟩
  · intro v p _ fetch
    have hp := bootPresent (bootRead (bt := bt) (v := v) (p := p) (.inr (.inr fetch)))
    obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp hp.2
    rw [(views (bt := bt) hp.1 pc).2.2.1] at fetch
    apply (permissions hp.1 pc).2.2
    cases x <;> simp_all only [Bool.false_eq_true,↓reduceIte,reduceCtorEq]
  · intro v p _ write
    have hp := bootPresent (el0ReadPA_of_el0WritePA _ _ write)
    obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp hp.2
    unfold Leak.el0WritePA? at write
    rw [(views (bt := bt) hp.1 pc).2.1] at write
    apply (permissions hp.1 pc).2.1
    cases w <;> simp_all only [Bool.false_eq_true,↓reduceIte,Option.map_none,reduceCtorEq]
  · intro v p _ tr
    have rd := bootRead tr
    have hp := bootPresent rd
    obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp hp.2
    rw [(readPA rd).1]
    exact ⟨bootRam hp,logicalOfRead (views hp.1 pc).2.2.2 (bootRam hp),bootMap hp.1 pc⟩
  · intro v w p _ write _ tr
    exact Nat.add_left_cancel ((readPA (el0ReadPA_of_el0WritePA _ _ write)).1.symm.trans
      (readPA (bootRead tr)).1)
  · intro v w p q _ tag a b
    rw [(readPA (bootRead a)).1,(readPA (bootRead b)).1]
    exact congrArg (fun n => _ + n) tag
  · intro v p _ tr y c cfg a d hd i hi
    have := belowTables (bootRead tr)
    have := (reads cfg a d hd).1
    omega

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
