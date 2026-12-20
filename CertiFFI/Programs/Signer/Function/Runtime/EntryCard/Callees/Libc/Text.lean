/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Return
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Text
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocStart
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscDefs
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.Static
public import CertiFFI.Programs.Signer.Interface.Facts

/-! A walk table that reads a generated listing gets its fetch facts, its validity and its row-0
start from the listing's checked facts and the loaded image. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.Bind
open CertiFFI.Card.Walk
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk (fetchFromImage)
open CertiFFI.Programs.Signer.Runtime.Listings (StaticAt)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open OSWitness.Contract
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch

/-- Table `a` reads listing `t` placed at `base`: row `k` holds word `idx k` at its address. -/
structure Reads (a : Table) (t : Listing.Text) (base : BitVec 64) (idx : Nat → Nat) : Prop where
  inside : ∀ k < a.len, idx k < t.count
  word : ∀ k < a.len, a.word k = t.words (idx k)
  pc : ∀ k < a.len, a.pc k = base + BitVec.ofNat 64 (4 * idx k)

/-- What the loaded image and the listing's checks give at a state. -/
structure Loaded (t : Listing.Text) (base : BitVec 64) (s : State) : Prop where
  checked : ∀ i < t.count, StaticAt t i
  image : Step.CodeImg (seeReset s) base (4 * t.count) t.byte
  align : base.toNat % 4 = 0
  low : base.toNat + 4 * t.count ≤ 2 ^ 55

private theorem mod64_mod4 (x : Nat) : x % 2 ^ 64 % 4 = x % 4 :=
  Nat.mod_mod_of_dvd x ⟨2 ^ 62, by decide⟩

/-- Derive `Loaded` for a generated listing from `ImageAt r s`, its `facts`, and its `image`. -/
theorem Loaded.ofImage {r : LaunchRecord} {t : Listing.Text} {s : State}
    (h : ImageAt r s)
    (checked : ∀ i < t.count, StaticAt t i)
    (image : Step.CodeImg (seeReset s) (r.base + t.entry) (4 * t.count) t.byte)
    (entryAlign : t.entry.toNat % 4 = 0)
    (entryBound : t.entry.toNat + 4 * t.count ≤ Facts.load2Vaddr + Facts.load2Memsz) :
    Loaded t (r.base + t.entry) s where
  checked := checked
  image := image
  align := by
    have ha := h.aligned
    rw [BitVec.toNat_add, mod64_mod4]
    omega
  low := by
    have hb := h.bound
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem untagged_inFootX {va : BitVec 64} {n : Nat} (h : va.toNat + n ≤ 2 ^ 55) :
    ∀ v, KitMem.InFootX va n v → KitMem.Untagged v := by
  rintro _ ⟨j, hj, rfl⟩
  unfold KitMem.Untagged
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem disjoint_inFootX {va base : BitVec 64} {n m : Nat}
    (sep : va.toNat + n ≤ base.toNat ∨ base.toNat + m ≤ va.toNat)
    (hv : va.toNat + n ≤ 2 ^ 55) (hb : base.toNat + m ≤ 2 ^ 55) :
    ∀ j < m, ¬ KitMem.InFootX va n (base + BitVec.ofNat 64 j) := by
  rintro j hj ⟨i, hi, eq⟩
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

variable {a : Table} {t : Listing.Text} {base : BitVec 64} {idx : Nat → Nat} {s : State}

theorem Reads.fetch (b : Reads a t base idx) (l : Loaded t base s) {k : Nat} (hk : k < a.len) :
    FetchAt s (a.pc k) (a.word k) := by
  have h := b.inside k hk
  rw [b.pc k hk, b.word k hk]
  exact fetchFromImage (words := t.words) l.image l.align l.low _ (by omega) (l.checked _ h).static

/-- Validity from plain facts: rows stay in the region, the listing is low, the return address
is not a listing word, and the write set is untagged and misses the listing bytes. -/
theorem Reads.valid (b : Reads a t base idx) (region : ∀ k < a.len, a.region (a.pc k))
    (low : base.toNat + 4 * t.count ≤ 2 ^ 55)
    (ret : ∀ i < t.count, base + BitVec.ofNat 64 (4 * i) ≠ a.ret)
    (unt : ∀ v, a.writes v → KitMem.Untagged v)
    (off : ∀ j < 4 * t.count, ¬ a.writes (base + BitVec.ofNat 64 j)) : a.Valid where
  region := region
  miss := fun i hi => by rw [b.pc i hi]; exact ret _ (b.inside i hi)
  low := fun i hi => by
    have h := b.inside i hi
    rw [b.pc i hi, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  clear := fun i hi j hj => by
    have h := b.inside i hi
    rw [b.pc i hi, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine Table.clearOfUntagged unt ?_ (off _ (by omega))
    unfold KitMem.Untagged
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- Validity for a read-only table whose region is the listing's word addresses. -/
theorem Reads.validReadOnly (b : Reads a t base idx) (l : Loaded t base s)
    (hreg : ∀ pc, (∃ i < t.count, pc = base + BitVec.ofNat 64 (4 * i)) → a.region pc)
    (hw : ∀ v, ¬ a.writes v)
    (ret : ∀ i < t.count, base + BitVec.ofNat 64 (4 * i) ≠ a.ret) : a.Valid :=
  b.valid (fun k hk => hreg _ ⟨idx k, b.inside k hk, b.pc k hk⟩) l.low ret
    (fun v hv => absurd hv (hw v)) (fun _ _ hv => hw _ hv)

/-- Validity for a table whose write set is a single contiguous range `InFootX dst n`. -/
theorem Reads.validInFootX (b : Reads a t base idx) (l : Loaded t base s)
    {dst : BitVec 64} {n : Nat}
    (hreg : ∀ pc, (∃ i < t.count, pc = base + BitVec.ofNat 64 (4 * i)) → a.region pc)
    (hw : ∀ v, a.writes v → KitMem.InFootX dst n v)
    (ret : ∀ i < t.count, base + BitVec.ofNat 64 (4 * i) ≠ a.ret)
    (hd : dst.toNat + n ≤ 2 ^ 55)
    (sep : dst.toNat + n ≤ base.toNat ∨ base.toNat + 4 * t.count ≤ dst.toNat) : a.Valid :=
  b.valid (fun k hk => hreg _ ⟨idx k, b.inside k hk, b.pc k hk⟩) l.low ret
    (fun v hv => untagged_inFootX hd v (hw v hv))
    (fun j hj hv => disjoint_inFootX sep hd l.low j hj (hw _ hv))

/-- Row 0 of a bound table starts the walk at any system entry state. -/
theorem Reads.start (b : Reads a t base idx) (l : Loaded t base s) (sys : SysEntry s)
    (level : s.regs.PSTATE.EL = 0#2)
    (pending : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (row : a.Row 0 s) (pos : 0 < a.len) : a.At s 0 s :=
  Table.entry row (sys.ready level pending row.pc (b.fetch l pos)) sys.small sys.btype rdd
    (fun _ hj => b.fetch l hj)

/-- Return site for a read-only table. -/
theorem returnSiteReadOnly {a : Table} {s : State}
    (lr : a.ret = s.regs.gpr[30]) (aligned : a.ret.toNat % 4 = 0)
    (low : a.ret.toNat + 4 ≤ 2 ^ 55) (hw : ∀ v, ¬ a.writes v) : a.ReturnSite s where
  lr := lr
  aligned := aligned
  low := low
  clear := fun j hj =>
    Table.clearOfUntagged (fun v hv => absurd hv (hw v))
      (by unfold KitMem.Untagged; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (hw _)

/-- Return site for a table whose write set is contained in `InFootX dst n`. -/
theorem returnSiteInFootX {a : Table} {s : State} {dst : BitVec 64} {n : Nat}
    (lr : a.ret = s.regs.gpr[30]) (aligned : a.ret.toNat % 4 = 0)
    (low : a.ret.toNat + 4 ≤ 2 ^ 55)
    (hw : ∀ v, a.writes v → KitMem.InFootX dst n v)
    (hd : dst.toNat + n ≤ 2 ^ 55)
    (sep : dst.toNat + n ≤ a.ret.toNat ∨ a.ret.toNat + 4 ≤ dst.toNat) : a.ReturnSite s where
  lr := lr
  aligned := aligned
  low := low
  clear := fun j hj =>
    Table.clearOfUntagged (fun v hv => untagged_inFootX hd v (hw v hv))
      (by unfold KitMem.Untagged; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (fun hv => disjoint_inFootX sep hd low j hj (hw _ hv))

end CertiFFI.Programs.Signer.Runtime.Bind
end
