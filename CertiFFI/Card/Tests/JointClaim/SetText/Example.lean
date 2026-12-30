import CertiFFI.Card.Tests.JointClaim.SetText.Used
/-! Alloc is assumed to return NULL or a fresh block of the requested size.
It changes only its own memory and leaves the pool pointers alone.
Alloc and release belong together by assumption. Nobody has compared this with their code. -/
noncomputable section
namespace CertiFFI.Card.Tests.SetText.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem used {own : Own} (f : Fits own) :
    Used base machine first own alloc () ∧ Used base machine first own release user :=
  usesBoth (plan := accessPlan base) f.facts
    ⟨loaded_,safe,det,noFar f.facts (by decide) only f.ag f.ap,by decide,link⟩
    f.ag f.ap entered (by decide) f.space f.canGive

theorem call {full : Bool} {used_ : Option Nat} (which : used_ = none ∨ used_ = some 0 ∨ used_ = some 1) :
    Joint.Example header .anywhere full used_ none models allowed (fun _ _ => 112) 112 (exactly value) handed := by
  obtain ⟨own, f⟩ := fits
  rw [handed_same]
  refine ⟨base, accessPlan base, machine, first, own, (), held, ⟨by decide, by decide⟩, loaded_, safe, det, entered, by decide, link,
    ⟨[⟨0, 0, 0, 0, none, .none, []⟩], failEnd held, nofun, rfl, trivial⟩, nofun, nofun, nofun,
    ⟨fun _ => f.ag, fun _ => f.ap, trivial⟩, ?_, ?_,
    ⟨nofun, nofun, trivial, trivial, fun w mem => .inl (by rw [List.mem_singleton.mp mem]),
      ⟨holder_given, pool_given, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    allowed_, room_.aligned, fun _ => room_, rfl, apart_, fun _ => ?_, nofun, ?_,
    fun _ => ⟨nofun, f.starts⟩, fun _ => ⟨?_, fun i hi => ?_⟩, fun _ => ⟨f.heap, only⟩,
    fun _ => ⟨?_, ordinary, trivial, trivial, nofun⟩, nofun, distinct⟩
  · intro k e
    rcases which with rfl | rfl | rfl
    · cases e
    · cases e; exact (used f).1
    · cases e; exact (used f).2
  · intro a mem no
    rcases List.mem_cons.mp mem with e | e
    · subst a; cases no
    · cases List.mem_singleton.mp e; cases no
  · unfold Header.Small; decide +kernel
  · change ApartAll (oneRoot header.blocks header.arrays)
      [⟨true, below first 112, 112⟩, ⟨true,holder.base first,16⟩, ⟨true,pool.base first,16⟩]
    rw [below_,holder_base,pool_base]; exact apart_below (by decide +kernel)
  · change AwayOr own 112 first (block held) (regions first)
    rw [block_]
    refine ⟨?_, fun a mem => .inl (f.away a mem)⟩
    intro a mem
    cases List.mem_singleton.mp mem
    exact f.away _ List.mem_cons_self
  · rw [f.bytes_,f.errno]
    exact ⟨i,by omega,rfl⟩
  · change ∀ a ∈ [(⟨true, holder.base first, 16⟩ : Memory.Area),⟨false,pool.base first,16⟩], 0 < a.size
    simp

theorem possible : (Says.described takesOne).Possible 64 header.library user := by
  obtain ⟨own, f⟩ := fits
  obtain ⟨_, _, _, h, v, _, _, o, _⟩ := (used f).2
  exact ⟨base, own, h, machine, v, ⟨by decide, by decide⟩, o.1⟩
end CertiFFI.Card.Tests.SetText.Example

namespace CertiFFI.Card.Tests.SetText
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
theorem places (base : BitVec 64) : MemoryOutside header base ∧ AssumedOutside header base ∧ PlacesInside header base := by
  refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
  · intro a mem d no
    rcases List.mem_cons.mp mem with e | e
    · subst a; cases no
    · cases List.mem_singleton.mp e; cases no
  · intro a mem d place
    rcases List.mem_cons.mp mem with e | e
    · subst a; cases List.mem_singleton.mp place
      exact ⟨code base, List.mem_cons_self, 10, (by show 11 < 29; decide), (at_get base).symm⟩
    · cases List.mem_singleton.mp e; cases List.mem_singleton.mp place
      exact ⟨code base, List.mem_cons_self, 17, (by show 18 < 29; decide), (at_put base).symm⟩

theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [] allowed (fun _ _ => 112) 112 none (fun _ => exactly value) handed where
  sound := SetText.sound
  settled := nofun
  fair _ := ⟨⟨trivial,trivial⟩,⟨Example.fair, Example.possible⟩, trivial⟩
  outside := fun base _ _ => places base
  aligned := fun base _ _ => (by decide +kernel : (((List.range 29).all fun i => width i == Claim.align (listing.op i)) && true) = true)
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Example.call (.inl rfl)⟩
  leaves i := i.elim0
  pointers := by
    intro k a some_ _
    match k, some_ with
    | 0, _ => exact ⟨(), none, Example.call (.inr (.inl rfl))⟩
    | 1, _ => exact ⟨(), none, Example.call (.inr (.inr rfl))⟩
  works := fun _ base _ low => works base low

theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [] allowed (fun _ _ => 112) 112 none (fun _ => exactly value) handed := result
end CertiFFI.Card.Tests.SetText
end
