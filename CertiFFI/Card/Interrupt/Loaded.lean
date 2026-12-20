/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Lanes
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrame

/-! Read each returned byte back through its own execution's address
translation. No equality of translations or descriptor draws is needed. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.TwoRunActionFrame
open IsaWitness.Release.Export.TwoRunCallNodes
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 20000

variable {s t r a : State} {v : VA} {n i al : Nat} {P : VA → Prop}
  {c d : Cfg} {acc acc' : ArmFull.AccessDescriptor} {x y : BitVec (n * 8)}

theorem loadedByte (span : SpanAt P v n al) (tables : Tables s)
    (profile : Profile s v n acc c) (load : DataLoadAcc acc)
    (post : ReadPost s (translate c (memOf s) (accessOf acc true) v) c.ee n x t)
    (hi : i < n) :
    ∃ q, el0ReadPA? s (v + BitVec.ofNat 64 i) = some q ∧
      s.mem.get? q = some (x.extractLsb' (8 * i) 8) := by
  have data : (acc.acctype == .AccessType_IFETCH) = false := by rw [profile.gpr]; rfl
  have unchanged := (readEffects tables profile.scope.cfg data post).2
  obtain ⟨alt,chosen,pa,_,_,_,ok,_,bytes,read,_⟩ := post
  have width : n ≤ 16 := by have := profile.width; omega
  have lane := laneRead profile.scope.cfg profile.quantity width profile.gpr load
    (successPA data chosen ok) hi
  refine ⟨pa + i,lane,?_⟩
  rw [← unchanged _ ⟨_,span.lowByte hi,.inl lane⟩,bytes]
  exact read i hi

theorem sameLoad (span : SpanAt P v n al) (left : Tables s) (right : Tables r)
    (profile : Profile s v n acc c) (profile' : Profile r v n acc' d)
    (load : DataLoadAcc acc) (load' : DataLoadAcc acc')
    (post : ReadPost s (translate c (memOf s) (accessOf acc true) v) c.ee n x t)
    (post' : ReadPost r (translate d (memOf r) (accessOf acc' true) v) d.ee n y a)
    (same : ∀ u : VA, P u → u.getLsbD 55 = false → ∀ p q,
      el0ReadPA? s u = some p → el0ReadPA? r u = some q → s.mem.get? p = r.mem.get? q) :
    x = y := by
  apply SvebM1b.eq_of_bytes
  intro j hj
  obtain ⟨p,px,bx⟩ := loadedByte span left profile load post hj
  obtain ⟨q,qy,by'⟩ := loadedByte span right profile' load' post' hj
  exact Option.some.inj (bx.symm.trans ((same _ (span.covers j hj) (span.lowByte hj)
    p q px qy).trans by'))

end CertiFFI.Card.Interrupt
end
