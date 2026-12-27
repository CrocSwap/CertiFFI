/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinGrants

/-! Separate the Linux page contract from the user's mappings. A mapping
has to contain a logical byte, even when reading it would take a fault.
The code bytes also have to be the ones the certificate describes. -/
open IsaWitness.Release.Export.KitMem (TagEq untag)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Entry.Interrupted CertiFFI.Card.Entry.Interrupted.TwinPlan
open CertiFFI.Card.Entry.Interrupted.TwinKeys
open CertiFFI.Card.Rules.Release.Export KitMem
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface
open IsaWitness.Release.Export.CodeFetchView (codeWord)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false

/-- On declared bytes, VMA permissions are constant on an untagged page.
The rule makes no demand on reserved addresses outside the declaration. -/
def PagePermissions (P : VA → Prop) (k : LinuxK) (bits : Nat) : Prop :=
  ∀ v u a, TagClosed P v → TagClosed P u → (untag v).toNat / 2 ^ bits = (untag u).toNat / 2 ^ bits →
    space.Allows k v a → space.Allows k u a

/-- The stored byte is independent of the top byte of its address.
Different offsets on a page may contain different values. -/
structure PageWise (P : VA → Prop) (k : LinuxK) (bits : Nat) : Prop where
  permissions : PagePermissions P k bits
  stored : ∀ v u, TagClosed P v → TagClosed P u → TagAlias v u → k.stored v = k.stored u

/-- The corresponding logical contract, also usable without TBI.
For a rejected tag its stored value must agree with a readable alias. -/
structure LogicalPages (P : VA → Prop) (k : LinuxK) (bits : Nat) (s : State) : Prop where
  permissions : PagePermissions P k bits
  contents : ∀ v u, TagClosed P v → TagClosed P u → TagAlias v u → Interrupt.content k s v = Interrupt.content k s u

/-- One check per untagged declared byte and code byte. The contents
clause rules out a readable mapping with no byte supplied on a miss. -/
structure Mapped (E : Env) (P : VA → Prop) (k : LinuxK) (s : State) : Prop where
  read : ∀ v, P v → space.Allows k (untag v) .read
  known : ∀ v, P v → (untag v).getLsbD 55 = false → (Interrupt.content k s (untag v)).isSome
  exec : ∀ p w, E.code p w → ∀ i < 4, space.Allows k (p + BitVec.ofNat 64 i) .exec

def CodeImage (E : Env) (k : LinuxK) (s : State) : Prop :=
  ∀ p w, E.code p w → p.toNat % 4 = 0 ∧ LineCert.WordStatic w ∧
    ∃ img : Nat → BitVec 8, codeWord (img 0) (img 1) (img 2) (img 3) = w ∧
      ∀ i < 4, Interrupt.content k s (p + BitVec.ofNat 64 i) = some (img i)

variable {k : LinuxK} {c : Cfg} {s : State} {P : VA → Prop} {E : Env}
  {v u : VA} {bits : Nat} {ps : List Nat}

private theorem untagNat (v : VA) : (untag v).toNat = v.toNat % 2 ^ 56 := by
  unfold untag
  rw [BitVec.toNat_and, show (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem untagAlias (v : VA) : TagAlias v (untag v) := by
  unfold TagAlias
  rw [untagNat, Nat.mod_mod]

private theorem sameHalf (tag : TagAlias v u) : v.getLsbD 55 = u.getLsbD 55 := by
  change v.toNat.testBit 55 = u.toNat.testBit 55
  unfold TagAlias at tag
  have e := congrArg (fun a : Nat => a.testBit 55) tag
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at e
  simpa using e

/-- When lower-half data addresses ignore their tags, PageWise suffices.
This uses the model's read translation, even if it faults. -/
theorem PageWise.logical (linux : PageWise P k bits) (cfg : cfgAt s 0 = some c)
    (up : UpperBlocked s) (tbi : c.tbi = true) : LogicalPages P k bits s := by
  refine ⟨linux.permissions, ?_⟩
  intro v u hv hu tag
  have rd : userMem s v = userMem s u := by
    have eq := sameHalf tag
    cases lo : v.getLsbD 55 with
    | true => rw [up.none lo, up.none (eq.symm.trans lo)]
    | false =>
      have sz := (sizes cfg).2.2
      have t := Arch.Export.CardArch.tagInsensitive' c (memOf s) ⟨false, true, false, true⟩ v u
        (by omega) tbi (by simp) (by apply BitVec.eq_of_toNat_eq; simpa only [BitVec.toNat_setWidth, TagAlias] using tag)
      have lower := lowConfig cfg (by decide)
      simp only [userMem, el0ReadByte?, lower v lo, lower u (eq.symm.trans lo),
        Option.bind_eq_bind, Option.bind_some, t]
  change (userMem s v <|> k.stored v) = (userMem s u <|> k.stored u)
  rw [rd, linux.stored v u hv hu tag]

theorem Mapped.mayRead (h : Mapped E P k s) (linux : PagePermissions P k bits)
    (hv : TagClosed P v) : space.Allows k v .read := by
  obtain ⟨u, hu, eq⟩ := id hv
  have dec : TagClosed P (untag u) := closedAlias (v := u) ⟨u, hu, rfl⟩ (untagAlias u)
  apply linux (untag u) v .read dec hv _ (h.read u hu)
  unfold TagEq at eq
  rw [eq]
  exact congrArg (fun x : VA => x.toNat / 2 ^ bits) (aliasEq (untagAlias u)).symm

theorem Mapped.knownAt (h : Mapped E P k s) (linux : LogicalPages P k bits s)
    (hv : TagClosed P v) (lo : v.getLsbD 55 = false) : (Interrupt.content k s v).isSome := by
  obtain ⟨u, hu, eq⟩ := id hv
  unfold TagEq at eq
  rw [linux.contents v (untag v) hv (closedAlias hv (untagAlias v)) (untagAlias v), eq]
  exact h.known u hu (by rw [← eq, ← sameHalf (untagAlias v)]; exact lo)

private theorem pageIndex (cfg : cfgAt s 0 = some c) (fit : v.toNat % 2 ^ 56 < 2 ^ c.iaBits) :
    pageNo c v = (untag v).toNat / 2 ^ granuleBits c.tgx := by
  have := (sizes cfg).2.2
  unfold pageNo
  rw [untagNat, ← Nat.mod_mod_of_dvd v.toNat (Nat.pow_dvd_pow 2 (show c.iaBits ≤ 56 by omega)),
    Nat.mod_eq_of_lt fit]

/-- The only remaining data about the call are the untagged mappings,
the code image and the same placement arithmetic as in AbsentStart. -/
theorem Mapped.absent (h : Mapped E P k s) (entry : Interrupted.Entry P k s)
    (poised : Poised s) (first : ∃ wd, E.code s.regs._PC wd)
    (cfg : cfgAt s 0 = some c) (enabled : Enabled c) (base : c.tableBase0 < 2 ^ c.oaBits)
    (pages : ∀ v, TagClosed P v → v.getLsbD 55 = false → pageNo c v ∈ ps ∧ v.toNat % 2 ^ 56 < 2 ^ c.iaBits)
    (room : 2 ^ 32 + (8 * ps.length + 1) * 2 ^ granuleBits c.tgx ≤ 2 ^ min 48 c.oaBits)
    (linux : LogicalPages P k (granuleBits c.tgx) s) (code : CodeImage E k s) :
    AbsentStart E P k c ps s := by
  refine ⟨entry, poised, first, cfg, enabled, base, pages, room, fun _ => h.knownAt linux,
    linux.contents, fun _ => h.mayRead linux.permissions, ?_, ?_⟩
  · intro v u a hv hu lv lu eq
    rw [pageIndex cfg (pages v hv lv).2, pageIndex cfg (pages u hu lu).2] at eq
    exact linux.permissions v u a hv hu eq
  · intro p w seen
    obtain ⟨al, st, img⟩ := code p w seen
    exact ⟨al, st, img, h.exec p w seen⟩

/-- With data TBI on, Linux need only supply a property of its own
permission and storage records on the declared addresses. -/
theorem Mapped.absentTBI (h : Mapped E P k s) (entry : Interrupted.Entry P k s)
    (poised : Poised s) (first : ∃ wd, E.code s.regs._PC wd)
    (cfg : cfgAt s 0 = some c) (enabled : Enabled c) (base : c.tableBase0 < 2 ^ c.oaBits)
    (pages : ∀ v, TagClosed P v → v.getLsbD 55 = false → pageNo c v ∈ ps ∧ v.toNat % 2 ^ 56 < 2 ^ c.iaBits)
    (room : 2 ^ 32 + (8 * ps.length + 1) * 2 ^ granuleBits c.tgx ≤ 2 ^ min 48 c.oaBits)
    (linux : PageWise P k (granuleBits c.tgx)) (tbi : c.tbi = true) (code : CodeImage E k s) :
    AbsentStart E P k c ps s := by
  have up : UpperBlocked s := upperBlocked entry.chip.nonSecure.1 entry.os.software.e0pd1
  exact h.absent entry poised first cfg enabled base pages room (linux.logical cfg up tbi) code

/-- An existing low-address example gives a joint witness once its
stored bytes (as opposed to its logical bytes) agree across tags. -/
theorem AbsentStart.mappedExample (h : AbsentStart E P k c ps s)
    (low : ∀ v, TagClosed P v → v.getLsbD 55 = false)
    (stored : ∀ v u, TagClosed P v → TagClosed P u → TagAlias v u → k.stored v = k.stored u) :
    PageWise P k (granuleBits c.tgx) ∧ Mapped E P k s ∧ CodeImage E k s := by
  have plain (v : VA) (hv : P v) : TagClosed P (untag v) :=
    closedAlias (v := v) ⟨v, hv, rfl⟩ (untagAlias v)
  refine ⟨⟨?_, stored⟩, ⟨fun v hv => h.mayRead _ (plain v hv),
    fun v hv => h.known _ (plain v hv), fun p w cw => (h.code p w cw).2.2.2⟩, ?_⟩
  · intro v u a hv hu eq
    apply h.uniform v u a hv hu (low v hv) (low u hu)
    rw [pageIndex h.cfg (h.pages v hv (low v hv)).2, pageIndex h.cfg (h.pages u hu (low u hu)).2]
    exact eq
  · intro p w cw
    obtain ⟨al, st, img, _⟩ := h.code p w cw
    exact ⟨al, st, img⟩

end CertiFFI.Card.Entry.CallSafety.Claim
end
