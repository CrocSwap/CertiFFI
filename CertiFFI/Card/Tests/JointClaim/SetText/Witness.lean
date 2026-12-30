import CertiFFI.Card.Tests.JointClaim.SetText.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Tests.SetText.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def begin_ : Own where
  bytes := fun _ q => bytes 0x100000040#64 32 q
  errno := 0x100000040#64
  given := fun _ p m => p = 0x100000020#64 ∧ m = 16
  whole := fun q => bytes 0x100000040#64 32 q ∨ bytes 0x100000020#64 16 q
  comes := fun _ _ _ _ => False
theorem lies {a n : Nat} {q : BitVec 64} (small : a + n < 2^64) : bytes (BitVec.ofNat 64 a) n q → a ≤ q.toNat ∧ q.toNat < a + n := by
  rintro ⟨i, hi, rfl⟩
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
theorem tidy : begin_.Tidy [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p m ⟨rfl, rfl⟩; decide
  · rintro p m k ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro p m ⟨rfl, rfl⟩ q a b
    have := lies (a := 0x100000020) (n := 16) (by decide) a
    have := lies (a := 0x100000040) (n := 32) (by decide) b
    omega
  · rintro p m p' k ⟨rfl, _⟩ ⟨rfl, _⟩ ne; exact absurd rfl ne
theorem fair : (Says.described takesOne).Fair user := by
  refine ⟨nofun, fun _ _ _ => ⟨⟨⟨(), (), ⟨(), (), (), (), (), ()⟩, []⟩, rfl⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩, fun _ _ _ _ _ _ _ _ _ _ _ => ⟨?_, rfl⟩⟩
  rfl

def CanGive (base : BitVec 64) (E : Env) (s : State) (own : Own) : Prop :=
  ∀ v, Owed E s alloc.entry .call (alloc.entry.start base s) 64 v →
    (getContract base own).Owes 64 E v →
    ∀ p, Fitting E (own.bytes []) own.errno v p (arg 64 v 1).toNat (.every 1) →
    ∃ t, Returns alloc.outside E v t .none own [] ∧ arg 64 t 0 = p ∧
      ∃ n, own.New (getH v t) (own.bytes []) (own.given []) t p (arg 64 v 1).toNat n (.every 1)

structure Fits (own : Own) : Prop where
  errno : own.errno = 0x100000040#64
  whole : ∀ q, own.whole q ↔ bytes 0x100000040#64 32 q ∨ bytes 0x100000020#64 16 q
  bytes_ : ∀ q, own.bytes [] q ↔ bytes 0x100000040#64 32 q
  given : ∀ p m, own.given [] p m ↔ p = 0x100000020#64 ∧ m = 16
  ag : assumesGet base machine first own held
  ap : assumesPut base machine first own held
  canGive : CanGive base machine first own
theorem fits : ∃ own, Fits own := by
  obtain ⟨own, e, w, b, g, _, _, h, ans⟩ := own_gives_new header models base begin_ machine first
    (fun a mem => by
      rcases List.mem_cons.mp mem with e | e
      · subst a; rfl
      · cases List.mem_singleton.mp e; rfl)
    ⟨trivial, fair, trivial⟩ ⟨by decide, by decide⟩ safe available
    (fun a mem => by
      rcases List.mem_cons.mp mem with e | e
      · subst a; exact fun told => absurd told (by decide)
      · cases List.mem_singleton.mp e; exact fun told => absurd told (by decide))
    distinct (fun _ => tidy)
    (fun i hi => ⟨i, by omega, rfl⟩)
  have each := h (touch first held)
  refine ⟨own, e, w, b, g, each.1 nofun, each.2.1 nofun, ?_⟩
  intro v owed due p fit
  obtain ⟨t, r, ret, ptr, n, new⟩ := ((ans 0 alloc () .here (by rw [getAt]; decide) .call [] v owed due).1 (.reg 1) (.every 1) rfl).2 p fit
  obtain rfl : r = Dealt.none := ret.2.2
  exact ⟨t, ret, ptr, n, new⟩

variable {own : Own}
theorem Fits.starts (f : Fits own) : own.Starts (block held) := by
  rw [block_]
  intro q
  rw [f.whole, f.bytes_]
  refine or_congr Iff.rfl ⟨fun b => ⟨_, List.mem_singleton_self _, 16, (f.given _ _).mpr ⟨rfl, rfl⟩, b⟩, ?_⟩
  rintro ⟨b, mem, m, given, inside⟩
  cases List.mem_singleton.mp mem
  obtain ⟨_, rfl⟩ := (f.given _ _).mp given
  exact inside
theorem Fits.range (f : Fits own) {q : BitVec 64} (w : own.whole q) : 0x100000020 ≤ q.toNat ∧ q.toNat < 0x100000060 := by
  rcases (f.whole q).mp w with w | w
  · have := lies (a := 0x100000040) (n := 32) (by decide) w; omega
  · have := lies (a := 0x100000020) (n := 16) (by decide) w; omega
theorem Fits.heap (f : Fits own) : HeapGiven own machine (block held) := by
  rw [block_]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, by decide, fun q w => ⟨q, ⟨?_, ?_⟩, rfl⟩⟩
  · intro p m h; exact tidy.pos p m ((f.given p m).mp h)
  · intro p m k h h'; exact tidy.one p m k ((f.given p m).mp h) ((f.given p k).mp h')
  · intro p m h q i o; exact tidy.out p m ((f.given p m).mp h) q i ((f.bytes_ q).mp o)
  · intro p m p' k h h'; exact tidy.apart p m p' k ((f.given p m).mp h) ((f.given p' k).mp h')
  · intro b mem
    cases List.mem_singleton.mp mem
    exact ⟨by decide, 16, by decide, by decide, (f.given _ _).mpr ⟨rfl, rfl⟩⟩
  · have := f.range w; omega
  · have := f.range w; omega


theorem Fits.away (f : Fits own) : AwayFrom own (regions first) := by
  unfold regions
  rw [below_, holder_base, pool_base]
  intro a mem q i w
  have := f.range w
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have := lies (a := 0x100000060) (n := 112) (by decide) i; omega
  · have := lies (a := 0x100000000) (n := 16) (by decide) i; omega
  · have := lies (a := 0x100000010) (n := 16) (by decide) i; omega

theorem Fits.facts (f : Fits own) : Facts machine first own held :=
  ⟨holder_given,pool_given,room_,f.starts,f.heap,f.away,apart_,allowed_.1,allowed_.2.1,allowed_.2.2⟩

theorem Fits.space (f : Fits own) :
    Fitting machine (own.bytes []) own.errno first 0x100000050 (size first).toNat (.every 1) := by
  rw [size_]
  have lib : ∀ q, bytes 0x100000050#64 1 q → own.bytes [] q := by
    rintro q ⟨i, hi, rfl⟩
    cases Nat.lt_one_iff.mp hi
    exact (f.bytes_ _).mpr ⟨16, by decide, by decide⟩
  refine ⟨by decide, by decide, Nat.mod_one _, lib, ?_, ?_, fun q h => f.heap.reach q (f.starts.within _ (lib q h))⟩
  · rw [f.errno]
    intro q h b
    have := lies (a := 0x100000050) (n := 1) (by decide) h
    have := lies (a := 0x100000040) (n := 4) (by decide) b
    omega
  · exact ⟨readable (a := 0x100000050) (n := 1) (by decide) (by decide), (budget.slice 5 1 (by decide)).byte⟩
end CertiFFI.Card.Tests.SetText.Example
end
