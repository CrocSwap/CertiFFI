/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim

noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry
open IsaWitness.Std
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false

private theorem append_some {α : Type} {xs ys : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : (xs ++ ys)[i]? = some a := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left hi, h]

private theorem slot_area {E : Env} {s : State} {d : Nat} {b : Block}
    (place : b.place = .start d) (use : b.use = .read) (nn : b.null = false) (size : b.size = 8) :
    ∀ (bs : List Block) (x : Ins bs) (k : Nat), bs[k]? = some b → All E s bs x →
      (areas s bs x)[k]? = some ⟨false, (Place.start d).address s, 8⟩ ∧
      Access.ReadGrant s ((Place.start d).address s) 8
  | [], _, _, h, _ => by simp at h
  | c :: cs, x, 0, h, given => by
    have eq : c = b := Option.some.inj h
    subst c
    have bg := given.1
    have some_ : ∃ y, OrNull.option b.null x.1 = some y := by
      generalize x.1 = val
      revert val
      rw [nn]
      exact fun val => ⟨val, rfl⟩
    obtain ⟨y, hy⟩ := some_
    rw [hy] at bg
    have grant := (BlockGiven.read bg (.inl use)).1
    constructor
    · rw [areas, List.getElem?_cons_zero, hy, use, Block.base, place, size]
      rfl
    · rwa [Block.base, place, size] at grant
  | c :: cs, x, k+1, h, given => by
    rw [areas, List.getElem?_cons_succ]
    exact slot_area place use nn size cs x.2 k h given.2

private theorem slot_unwritten {all : List Area} {meet : List (Nat × Nat × Meet)}
    {i : Nat} {p q : BitVec 64} (slot : all[i]? = some ⟨false,p,8⟩)
    (apart : ApartAll meet all) (free : ∀ m ∈ meet, m.1 ≠ i ∧ m.2.1 ≠ i)
    (inSlot : bytes p 8 q) : ∀ a ∈ all, a.written = true → ¬ bytes a.start a.size q := by
  have pair {j k : Nat} (hj : j < all.length) (hk : k < all.length) (lt : j < k)
      (which : j = i ∨ k = i) (written : all[j].written = true ∨ all[k].written = true)
      (one : bytes all[j].start all[j].size q) (two : bytes all[k].start all[k].size q) : False := by
    have forbid (m : Meet) (mem : (j,k,m) ∈ meet) : False :=
      which.elim (free _ mem).1 (free _ mem).2
    rcases apart j k hj hk lt with ⟨x,y⟩ | sep | ⟨mem,_⟩ | mem
    · exact written.elim (fun e => Bool.false_ne_true (x.symm.trans e))
        (fun e => Bool.false_ne_true (y.symm.trans e))
    · obtain ⟨u, hu, eu⟩ := one
      obtain ⟨v, hv, ev⟩ := two
      have lim := sep v hv
      rw [← ev, eu, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at lim
      exact Nat.not_le_of_lt hu (Nat.le_trans lim (Nat.mod_le _ _))
    · exact forbid _ mem
    · exact forbid _ mem
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp slot
  have here : bytes all[i].start all[i].size q := by rw [eq]; exact inSlot
  intro a mem w hit
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  have ne : i ≠ j := by
    intro e
    subst j
    rw [eq] at w
    cases w
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact pair hi hj lt (.inl rfl) (.inr w) here hit
  · exact pair hj hi gt (.inr rfl) (.inl w) hit here

private theorem kept_byte {s t : State} {own : Own} {all : List Area} {o : Outside} {lib : Bool}
    {q : BitVec 64} {still : List (BitVec 64 × Nat)} {V : Bytes} {P g sp fl}
    (ending : atEnd o P s g sp fl V t) (others : Others o lib own s all V still)
    (low : Untagged q) (present : (memory s q).isSome = true)
    (free : ∀ a ∈ all, a.written = true → ¬ bytes a.start a.size q)
    (away : lib = true → ¬ own.whole q) : memory t q = memory s q := by
  refine (ending.2.2.2.2 q low).trans ?_
  cases o with
  | quiet =>
    cases lib with
    | false => exact others q free
    | true => exact others q free (away rfl)
  | system _ => exact others q present free fun l w => False.elim (away l w)

/-- All eight bytes at the *entry* PC plus d survive either kind of end.
When library memory may change, exclude a slot handed back to the allocator
by requiring that the slot lie outside that memory. -/
theorem start_kept {H : Header} {maxStack d : Nat} {b : Block} (ok : H.sound maxStack = true)
    (mem : b ∈ H.blocks) (place : b.place = .start d)
    {models : Models H.assumed} {base : BitVec 64} {allowed : H.Seen → H.Held → Prop}
    {stack : H.Seen → H.Held → Nat} {plan : AccessPlan} {E : Env} {s t : State}
    {own : Own} {h : Hidden H.guard} {m : H.Held} {handed : List (BitVec 64 × Nat)}
    {hist : History} {e : End H}
    (pre : H.Premises models base allowed stack plan E s own h m handed)
    (done : H.Holds base s own m (stack (H.seen s) m)
      (H.allAreas base s h (stack (H.seen s) m) m ++ H.errnoArea own) handed hist t e)
    (away : (∀ q, bytes ((Place.start d).address s) 8 q → ¬ own.whole q) ∨ H.library = false) :
    ∀ q, bytes ((Place.start d).address s) 8 q → memory t q = memory s q := by
  have starts := (Bool.and_eq_true _ _ |>.mp ok).1
  have meet := (Bool.and_eq_true _ _ |>.mp starts).2
  have all := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp
    (Bool.and_eq_true _ _ |>.mp starts).1).1).2
  have bs := (Bool.and_eq_true _ _ |>.mp all).1
  have rule := List.all_eq_true.mp bs b mem
  rw [place] at rule
  simp only [Place.hasStart, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at rule
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  have given := pre.2.2.2.1
  have apart := pre.2.2.2.2.2.2.1
  obtain ⟨slot, grant⟩ := slot_area place rule.1.2.1.1 rule.1.2.1.2 rule.2.1.1
    H.blocks m.blocks k hk given.2.2.2.2.2.1
  let all := H.allAreas base s h (stack (H.seen s) m) m ++ H.errnoArea own
  have here : all[k+1]? = some ⟨false, (Place.start d).address s, 8⟩ := by
    unfold all
    apply append_some
    rw [Header.allAreas, List.getElem?_cons_succ]
    apply append_some
    apply append_some
    apply append_some
    apply append_some
    unfold Header.argumentAreas
    exact append_some (append_some slot)
  have ip : H.meetPlaces[k+1]? = some (.start d) := by
    rw [Header.meetPlaces, List.getElem?_cons_succ]
    apply append_some
    rw [List.getElem?_map, hk, Option.map_some, place]
  have free : ∀ a ∈ H.meet, a.1 ≠ k+1 ∧ a.2.1 ≠ k+1 := by
    intro a ha
    have pair := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp meet a ha)
    constructor
    · intro e
      have bad := pair.1
      rw [e, ip] at bad
      cases bad
    · intro e
      have bad := pair.2
      rw [e, ip] at bad
      cases bad
  intro q hq
  have unchanged := slot_unwritten here apart free hq
  have out : H.library = true → ¬ own.whole q := by
    intro lib
    exact away.elim (fun a => a q hq) (fun no => False.elim (Bool.false_ne_true (no.symm.trans lib)))
  obtain ⟨j, hj, rfl⟩ := hq
  have low : Untagged ((Place.start d).address s + BitVec.ofNat 64 j) := by
    apply CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt
    have := grant.low
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  cases e with
  | returns =>
    obtain ⟨g,V,_,ending,_,_,_,_,_,_,others,_⟩ := done
    exact kept_byte ending others low (grant.present j hj) unchanged out
  | leaves =>
    obtain ⟨g,n,fl,V,_,ending,_,_,_,others,_⟩ := done
    exact kept_byte ending others low (grant.present j hj) unchanged out
  | asks => cases done

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
