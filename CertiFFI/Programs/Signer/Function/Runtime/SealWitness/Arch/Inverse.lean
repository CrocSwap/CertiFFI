/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Views

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine OSWitness.Contract ProgramWitness
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

variable {c : Cfg} {v : VA}

def Present (v : VA) := untag v < 2^31 ∧ (pageClass (vpn v * 4096)).isSome = true

theorem miss (hc : Low c) (hv : untag v < 2^48) (absent : ¬Present v) :
    ∃ l, walk bt c v = .error (.translation,l) := by
  rcases route (bt := bt) hc hv with ⟨low,h⟩ | ⟨_,h⟩
  · have nil : pageClass (vpn v * 4096) = none := by
      cases e : pageClass (vpn v * 4096) with
      | none => rfl
      | some a => exact False.elim (absent ⟨low,by rw [e]; rfl⟩)
    have lim : vpn v < 0x80000 := by unfold vpn; omega
    have addr : c.descAddr 3 (baseAt (4 + untag v / 2^21)) v = atWord (2048 + vpn v) :=
      lastWord hc low
    refine ⟨3,h.trans (invalid hc 0 (by omega) addr ?_)⟩
    rw [slot,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left,leaf,nil]
    rfl
  · exact h

theorem fault (cfg : cfgAt (stateOf bt) v = some c) (absent : ¬Present v) (a : Access) :
    okAttrs (translate c (memOf (stateOf bt)) a v) = none := by
  by_cases stop : (c.epd || c.vaOutOfRange a v || c.e0pd) = true
  · rw [IsaWitness.Std.Translate.translate_noleaf _ _ _ _ stop]; rfl
  obtain ⟨d,hd,hd'⟩ := half (bt := bt) v
  rw [cfg] at hd; cases hd
  rcases hd' with ⟨lo,hc⟩|⟨_,h⟩
  · have lt : untag v < 2^48 := by
      unfold untag
      cases t : c.tbid && a.fetch <;>
        simp [Cfg.vaOutOfRange,Cfg.addrTop,t,hc.tbi,hc.ia,hc.epd,hc.e0pd,lo,field,
          Nat.shiftRight_eq_div_pow] at stop <;> omega
    obtain ⟨l,hl⟩ := miss (bt := bt) hc lt absent
    unfold walk at hl
    generalize he : c.walkFrom (memOf (stateOf bt)) v 4 c.startLevel c.tableBase0 {} = p at hl
    obtain ⟨rs,p⟩ := p
    change p = _ at hl; subst p
    unfold translate; rw [ite_eq_right stop, he]; rfl
  · simp [h] at stop

theorem present {m : MapEntry} (hm : userMap (stateOf bt) v = some m) : Present v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨c,h,_⟩ := half (bt := bt) v
  have re : readTranslation (stateOf bt) v = some (translate c (memOf (stateOf bt)) rd v) := by
    unfold readTranslation UserTranslation.readTranslation; rw [h]; rfl
  have ex : fetchTranslation (stateOf bt) v = some (translate c (memOf (stateOf bt)) fe v) := by
    unfold fetchTranslation UserTranslation.fetchTranslation; rw [h]; rfl
  simp [userMap,re,ex,Option.filter,fault h no] at hm

theorem mapping {m : MapEntry} (hm : userMap (stateOf bt) v = some m) :
    m.pa = physAt v ∧ m.perms.read = true ∧
      pageClass (vpn v * 4096) = some (m.perms.write,m.perms.exec) ∧
      m.af = true ∧ m.dbm = false ∧ m.writeUpdate = none := by
  obtain ⟨low,pc⟩ := present hm
  cases h : pageClass (vpn v * 4096) with
  | none => rw [h] at pc; contradiction
  | some p =>
    obtain ⟨w,x⟩ := p
    obtain ⟨m',e,pa,per,rest⟩ := mappedView (bt := bt) low h
    rw [hm] at e; cases e
    exact ⟨pa,by rw [per],by rw [per],rest⟩

theorem alias {v w : VA} {m n : MapEntry} (mv : userMap (stateOf bt) v = some m)
    (mw : userMap (stateOf bt) w = some n) (eq : m.pa = n.pa) : TagAlias v w := by
  rw [(mapping mv).1,(mapping mw).1] at eq
  exact Nat.add_left_cancel eq

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
