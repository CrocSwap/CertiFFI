/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Machine

/-! Data 7, 8, 8 and search value 8. The library owns four bytes at err and has given out the 24 bytes at b. The entry hands back exactly that block. -/
noncomputable section
namespace CertiFFI.Card.Tests.Forget
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Walk CertiFFI.Card.Entry.CallSafety.Versions
open Fields
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Tests.Forget CertiFFI.Card.Tests.Forget.Steps.forget
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
namespace Example
def ns : List Item := [item 0 b 7, item a c 8, item b 0 8]
def held : H.Held := ⟨(((#v[a],#v[c],()) : Contents ends.parts),()),(),(),(),(),(),(ns,())⟩
def own : Own where
  errno := err
  bytes _ := Claim.bytes err 4
  given _ p n := p = b ∧ n = 24
  whole q := Claim.bytes err 4 q ∨ Claim.bytes b 24 q
  comes _ _ _ _ := False

theorem headGiven : BlockGiven ends machine s0 held.blocks.1 := by
  have h := headWritten (s := s0) (V := memory s0) (a := a) (b := c)
    (by rw [x0]; exact view 0 a (by decide) (by decide +kernel))
    (by rw [x0]; exact view 8 c (by decide) (by decide +kernel))
  refine ⟨?_,?_,?_,fun _ => ⟨?_,h.1,h.2.1⟩,fun _ => ?_⟩
  all_goals rw [x0]
  · decide
  · decide
  · decide
  · exact grant.sub 0 16 (by decide)
  · exact writeGrant.sub 0 16 (by decide)

theorem nodeGiven (i off : Nat) (p q x : BitVec 64) (atBase : ptr s0 i = base + BitVec.ofNat 64 off)
    (fit : off + 24 ≤ 88) (al : off % 8 = 0)
    (v0 : wordView (memory s0) (base + BitVec.ofNat 64 off + 0#64) 8 p)
    (v1 : wordView (memory s0) (base + BitVec.ofNat 64 off + 8#64) 8 q)
    (v2 : wordView (memory s0) (base + BitVec.ofNat 64 off + 16#64) 8 x) :
    BlockGiven (items.at i) machine s0 (item p q x) := by
  have eq : (items.at i).base s0 = base + BitVec.ofNat 64 off := atBase
  have v := nodeWritten (s := s0) i (V := memory s0) (a := p) (b := q) (x := x)
    (by rwa [atBase]) (by rwa [atBase]) (by rwa [atBase])
  have small : (base + BitVec.ofNat 64 off).toNat = 0x100000000 + off := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  refine ⟨?_,?_,?_,fun _ => ⟨?_,v.1,v.2.1⟩,fun _ => ?_⟩
  all_goals rw [eq]
  · intro e; rw [e] at small; change 0 = _ at small; omega
  · exact (grant.sub off 24 fit).low
  · change _ % 8 = 0
    rw [small]; omega
  · exact grant.sub off 24 fit
  · exact writeGrant.sub off 24 (by omega)

theorem listGiven : ListGiven items machine s0 ns := by
  refine ⟨⟨?_,nullPtr⟩,?_⟩
  · intro i hi
    change i < 3 at hi
    change ptr s0 i ≠ 0
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [firstPtr]; decide
    · rw [middlePtr]; decide
    · rw [lastPtr]; decide
  · intro i hi
    change i < 3 at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact nodeGiven 0 16 0 b 7 firstPtr (by decide) (by decide)
        (view 16 0 (by decide) (by decide +kernel))
        (view 24 b (by decide) (by decide +kernel))
        (view 32 7 (by decide) (by decide +kernel))
    · exact nodeGiven 1 40 a c 8 middlePtr (by decide) (by decide)
        (view 40 a (by decide) (by decide +kernel))
        (view 48 c (by decide) (by decide +kernel))
        (view 56 8 (by decide) (by decide +kernel))
    · exact nodeGiven 2 64 b 0 8 lastPtr (by decide) (by decide)
        (view 64 b (by decide) (by decide +kernel))
        (view 72 0 (by decide) (by decide +kernel))
        (view 80 8 (by decide) (by decide +kernel))

theorem given : H.given 0 machine s0 own () held :=
  ⟨nofun,nofun,trivial,trivial,nofun,⟨headGiven,trivial⟩,trivial,trivial,trivial,trivial,trivial,⟨listGiven,trivial⟩⟩
theorem ok : allowed (H.seen s0) held := by
  refine ⟨?_,⟨?_,rfl⟩⟩
  · change key s0 ≠ 0
    rw [x1]; decide
  · exact ⟨by decide,rfl,rfl,by decide,rfl,rfl,by decide,rfl,rfl,rfl⟩

theorem hit : hs s0 held = [(b,24)] := by
  have e := Handed.Node.handed_eq H found (m := held) [] found_sound (E := machine) (s := s0)
    ⟨headGiven,trivial⟩ trivial ⟨listGiven,trivial⟩
  refine e.trans ?_
  change (if key s0 = 0#64 then [] else Handed.Node.searchNow s0 items 16 (key s0) 0 3) = _
  rw [x1,ite_eq_right (by decide)]
  have first : Handed.Node.keyAt s0 items 16 0 = 7 := by
    change number (memory s0) (ptr s0 0 + 16#64) 8 = _
    rw [firstPtr]
    exact number_of_view (view 32 7 (by decide) (by decide +kernel))
  have second : Handed.Node.keyAt s0 items 16 1 = 8 := by
    change number (memory s0) (ptr s0 1 + 16#64) 8 = _
    rw [middlePtr]
    exact number_of_view (view 56 8 (by decide) (by decide +kernel))
  rw [← middlePtr]
  apply Handed.Node.searchNow_found (i := 1) (by decide)
  · intro j hj
    have : j = 0 := by omega
    subst j
    change Handed.Node.keyAt s0 items 16 0 ≠ 8
    rw [first]; decide
  · exact second

abbrev nodeAreas : List Area := [⟨true,a,24⟩,⟨true,b,24⟩,⟨true,c,24⟩]
abbrev allAreas : List Area := ⟨true,0x100000070#64,4624⟩ :: ⟨true,base,16⟩ :: nodeAreas
theorem areas : H.allAreas 0 s0 () 4624 held = allAreas := by
  refine (areas_eq s0 () held).trans ?_
  change ([⟨true,0x100000070#64,4624⟩,⟨true,ends.base s0,16⟩,⟨true,ptr s0 0,24⟩,⟨true,ptr s0 1,24⟩,⟨true,ptr s0 2,24⟩] : List Area) = _
  rw [x0,firstPtr,middlePtr,lastPtr]

theorem begins : own.Starts [(b,24)] := by
  intro q
  change (Claim.bytes err 4 q ∨ Claim.bytes b 24 q) ↔ Claim.bytes err 4 q ∨ ∃ t ∈ [(b,24)], own.Block [] t.1 q
  simp [Own.Block,own]

theorem heap : HeapGiven own machine [(b,24)] := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,by simp,?_⟩
  · rintro p m ⟨rfl,rfl⟩; decide
  · rintro p m n ⟨rfl,rfl⟩ ⟨_,rfl⟩; rfl
  · rintro p m ⟨rfl,rfl⟩ q ⟨j,hj,e⟩ ⟨i,hi,d⟩
    have h := congrArg BitVec.toNat (e.symm.trans d)
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at h
    omega
  · rintro p m r n ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ne; exact False.elim (ne rfl)
  · intro t mt; cases List.mem_singleton.mp mt
    exact ⟨by decide,24,by decide,by decide,rfl,rfl⟩
  · intro q h
    refine ⟨q,?_,?_⟩
    · change 0x100000000 ≤ q.toNat ∧ q.toNat < 0x100000000 + 4736
      rcases h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ <;>
        simp only [BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega
    · exact .refl _

theorem separate : AwayOr own 4624 s0 [(b,24)] allAreas := by
  have outside : ∀ A ∈ allAreas, A.start ≠ b → ∀ q, Claim.bytes A.start A.size q → ¬ own.whole q := by
    intro A ma ne q x y
    simp only [allAreas,nodeAreas,List.mem_cons,List.not_mem_nil,or_false] at ma
    obtain ⟨j,hj,e⟩ := x
    rcases y with ⟨i,hi,e'⟩ | ⟨i,hi,e'⟩ <;>
      have d := congrArg BitVec.toNat (e.symm.trans e') <;>
      rcases ma with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ne rfl | simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at d hj; omega
  constructor
  · intro A ma; cases List.mem_singleton.mp ma
    exact outside _ (List.mem_cons_self ..) (show 0x100000070#64 ≠ b by decide)
  · intro A ma
    by_cases e : A.start = b
    · right
      refine ⟨(b,24),List.mem_cons_self ..,?_⟩
      simp only [allAreas,nodeAreas,List.mem_cons,List.not_mem_nil,or_false] at ma
      rcases ma with rfl|rfl|rfl|rfl|rfl <;> first | exact fun _ x => x | exact False.elim (absurd e (by decide))
    · exact .inl (outside A ma e)

theorem resultCall :
    value (H.seen s0) held (returned 1 a c [item 0 c 7,item a c 8,item a 0 8] [b]) := by
  unfold value
  rw [show (H.seen s0).x 1 = 8 from x1]
  exact ⟨rfl,⟨by decide,rfl,rfl,by decide,rfl,rfl,rfl⟩,rfl⟩
