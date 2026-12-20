/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Mirrors
public import CertiFFI.Card.Interrupt.Lanes

/-! One quantity of a store installs its bytes through its own mapping.
For crossing pairs this applies independently to the two halves. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak (el0WritePA?)
open IsaWitness.Release.Export.TwoRunActionFrame
open IsaWitness.ModelIface.Step.Export.PairRetrySupply
set_option autoImplicit false
set_option maxRecDepth 20000

structure Written (s : State) (m m' : Memory) (v : VA) (n : Nat)
    (bytes : Nat → BitVec 8) : Prop where
  inside : ∀ i < n, ∃ q, el0WritePA? s (v + BitVec.ofNat 64 i) = some q ∧
    m'.get? q = some (bytes i)
  changed : ∀ q, UserByte s q → m.get? q ≠ m'.get? q →
    ∃ i < n, el0WritePA? s (v + BitVec.ofNat 64 i) = some q

variable {s t r : State} {c : Cfg} {n al : Nat} {v : VA} {P : VA → Prop}
  {m m' a a' : Memory} {bytes bytes' : Nat → BitVec 8} {acc : ArmFull.AccessDescriptor}

theorem Written.back (h : Written t m m' v n bytes) (f : WalkFrame s t) :
    Written s m m' v n bytes := by
  constructor
  · intro i hi
    obtain ⟨q,wr,e⟩ := h.inside i hi
    exact ⟨q,(f.write _).symm.trans wr,e⟩
  · rintro q ⟨x,lo,tr⟩ diff
    obtain ⟨i,hi,wr⟩ := h.changed q ⟨x,lo,(f.translated_iff x q).mpr tr⟩ diff
    exact ⟨i,hi,(f.write _).symm.trans wr⟩

theorem Written.mirror (left : Written s m m' v n bytes)
    (right : Written r a a' v n bytes') (sp : SpanAt P v n al)
    (eq : ∀ i < n, bytes i = bytes' i) : Mirrors P s r m m' a' := by
  intro q byte diff
  obtain ⟨i,hi,wr⟩ := left.changed q byte diff
  obtain ⟨p,w,b⟩ := left.inside i hi
  obtain rfl := Option.some.inj (wr.symm.trans w)
  obtain ⟨y,w',b'⟩ := right.inside i hi
  refine ⟨_,sp.covers i hi,?_,wr,y,_,w',b,?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    have := sp.low
    omega
  · rw [eq i hi]; exact b'

theorem pairOfScalar {x : BitVec (8 * n)} {res : Result} {ee : Bool}
    (h : StorePost s res ee n x t) : PairPost s res ee n x t := by
  obtain ⟨alt,mem,p,a,g,b,ok,regs,bytes,_,_,tail⟩ := h
  exact ⟨alt,mem,p,a,g,b,ok,regs,bytes,tail⟩

private theorem insertsPresent (xs : List Nat) (pa : Nat) (value : Nat → BitVec 8)
    (m : Memory) (q : Nat) (h : (m.get? q).isSome) :
    ((xs.foldl (fun a j => a.insert (pa + j) (value j)) m).get? q).isSome := by
  induction xs generalizing m with
  | nil => exact h
  | cons i xs ih =>
    apply ih
    rw [Std.ExtHashMap.get?_eq_getElem?,Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact h

theorem storeEffects {x : BitVec (8 * n)} (sp : SpanAt P v n al) (tables : Tables s)
    (profile : LaneProfile s v n acc c) (store : StoreAcc acc)
    (post : PairPost s (translate c (memOf s) (accessOf acc true) v) c.ee n x t) :
    WalkFrame s t ∧ Written s s.mem t.mem v n (fun i => x.extractLsb' (8 * i) 8) := by
  have data : (acc.acctype == .AccessType_IFETCH) = false := by rw [profile.gpr]; rfl
  obtain ⟨pa,res,f⟩ := pairFrame profile.cfg data post
  have lane {i : Nat} (hi : i < n) := laneWrite profile.cfg profile.quantity profile.width profile.gpr store res hi
  have present : ∀ q, (s.mem.get? q).isSome → (t.mem.get? q).isSome := by
    obtain ⟨alt,_,p,_,_,_,_,_,mem,_⟩ := post
    intro q hq
    rw [mem,IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.storeBytes_eq_range
      (hMF := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch)]
    exact insertsPresent (List.range n) p (fun i => x.extractLsb' (8 * i) 8) _ q
      (IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.applyUpdate_isSome
        (hMF := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch) _ _ _ _ hq)
  refine ⟨walkOfAction f tables present (fun i hi => ⟨_,sp.lowByte hi,.inr (.inl
    (lane (i := i) hi))⟩),?_⟩
  obtain ⟨alt,chosen,p,_,_,_,ok,_,inside,out⟩ := pairPost_physFrame post
  obtain rfl := Option.some.inj (res.symm.trans (successPA data chosen ok))
  refine ⟨fun i hi => ⟨_,lane (i := i) hi,inside i hi⟩,?_⟩
  intro q byte diff
  have bounds : pa ≤ q ∧ q < pa + n := by
    apply Classical.byContradiction
    intro h
    exact diff (out q h fun u hu range => byte.outside tables profile.cfg chosen
      ⟨u,hu,range⟩).symm
  refine ⟨q - pa,by omega,?_⟩
  have wr := lane (i := q - pa) (by omega)
  rwa [Nat.add_sub_of_le bounds.1] at wr

end CertiFFI.Card.Interrupt
end
