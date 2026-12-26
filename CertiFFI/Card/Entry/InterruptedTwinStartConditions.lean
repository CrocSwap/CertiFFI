/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinCall
public import CertiFFI.Card.Entry.InterruptedTwinMark
public import CertiFFI.Card.Entry.InterruptedTwinRoot

/-! The conditions on a real start in which declared pages may be absent, without any word about tables, places or
marks. The rights of the pages of the twin are read off from what Linux allows. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.RetryPlan
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Entry.Interrupted.TwinPlan
open CertiFFI.Card.Entry.Interrupted.TwinKeys
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
variable {E : Env} {s : State} {scope declared : BitVec 64 → Prop} {c : Cfg} {ps : List Nat} {launch : Launch} {kernel : LinuxK}

/-- What must hold at a real start. A declared page may be absent if Linux keeps its bytes. `ps` contains the numbers of
the declared pages. -/
structure AbsentStart (E : Env) (declared : BitVec 64 → Prop) (kernel : LinuxK) (c : Cfg) (ps : List Nat) (s : State) : Prop where
  entry : Interrupted.Entry declared kernel s
  poised : Interrupted.Poised s
  first : ∃ wd, E.code s.regs._PC wd
  /-- `c` holds the settings of the lower half of the address space. -/
  cfg : cfgAt s 0#64 = some c
  enabled : Enabled c
  base : c.tableBase0 < 2 ^ c.oaBits
  pages : ∀ v, TagClosed declared v → v.getLsbD 55 = false → pageNo c v ∈ ps ∧ v.toNat % 2 ^ 56 < 2 ^ c.iaBits
  room : 2 ^ 32 + (8 * ps.length + 1) * 2 ^ granuleBits c.tgx ≤ 2 ^ min 48 c.oaBits
  /-- Every declared byte is in memory, or Linux keeps it. -/
  known : ∀ v, TagClosed declared v → v.getLsbD 55 = false → (Interrupt.content kernel s v).isSome
  /-- The top byte of an address does not matter for the content. -/
  tagless : ∀ v u, TagClosed declared v → TagClosed declared u → TagAlias v u →
    Interrupt.content kernel s v = Interrupt.content kernel s u
  mayRead : ∀ v, TagClosed declared v → space.Allows kernel v .read
  /-- Linux gives rights to whole pages. -/
  uniform : ∀ v u a, TagClosed declared v → TagClosed declared u → v.getLsbD 55 = false → u.getLsbD 55 = false →
    pageNo c v = pageNo c u → space.Allows kernel v a → space.Allows kernel u a
  code : ∀ p w, E.code p w → p.toNat % 4 = 0 ∧ CertiFFI.Card.Rules.Release.Export.LineCert.WordStatic w ∧
    (∃ img : Nat → BitVec 8, codeWord (img 0) (img 1) (img 2) (img 3) = w ∧
      ∀ i < 4, Interrupt.content kernel s (p + BitVec.ofNat 64 i) = some (img i)) ∧
    ∀ i < 4, space.Allows kernel (p + BitVec.ofNat 64 i) .exec

open Classical in
/-- Linux allows this access to a declared byte of the page. -/
def allowedOn (declared : BitVec 64 → Prop) (kernel : LinuxK) (c : Cfg) (a : AccessKind) (n : Nat) : Bool :=
  decide (∃ v, TagClosed declared v ∧ v.getLsbD 55 = false ∧ pageNo c v = n ∧ space.Allows kernel v a)

open Classical in
theorem allowedOn_iff {a : AccessKind} {n : Nat} : allowedOn declared kernel c a n = true ↔
    ∃ v, TagClosed declared v ∧ v.getLsbD 55 = false ∧ pageNo c v = n ∧ space.Allows kernel v a := by
  unfold allowedOn; exact decide_eq_true_iff

/-- An address without a top byte that lies in the input range is in range for every access. -/
theorem plainRange {v : BitVec 64} (short : c.iaBits ≤ 55) (h : v.toNat < 2 ^ c.iaBits) (a : Translate.Access) :
    c.vaOutOfRange a v = false := by
  have up : upperHalf v = false := by
    change v.toNat.testBit 55 = false
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) short))
  unfold Cfg.vaOutOfRange
  simp only [up, Bool.false_eq_true, ite_false, field, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h, Nat.zero_mod]
  split <;> rfl

/-- A writable, executable page becomes read-execute under WXN. -/
def writeOn (declared : BitVec 64 → Prop) (kernel : LinuxK) (c : Cfg) (n : Nat) : Bool :=
  allowedOn declared kernel c .write n && !(c.wxn && allowedOn declared kernel c .exec n)

theorem AbsentStart.real (h : AbsentStart E declared kernel c ps s) (good : E.Safe) (inside : Interrupted.CodeIn E declared) :
    ∃ wd qs kind gp, RealStart E declared kernel s.regs._PC wd c qs kind
      (writeOn declared kernel c) (allowedOn declared kernel c .exec) gp s := by
  have cfg : ∀ v : BitVec 64, v.getLsbD 55 = false → cfgAt s v = some c := fun v lo => by
    rw [IsaWitness.Std.UserView.cfgAt_sameVARange s v 0#64 (by rw [lo]; rfl)]; exact h.cfg
  have sz := sizes h.cfg
  have geo := geometry h.cfg
  obtain ⟨kind, eight, settings⟩ := (enabled_iff h.cfg).mp h.enabled
  obtain ⟨wd, first⟩ := h.first
  have old := (MachineProfile.ofEntry (s := s) h.entry.chip h.entry.os h.entry.run h.entry.host.1 h.entry.host.2.1
    h.entry.host.2.2 (h.entry.core.facts.get (by simp [claimRows])) (h.entry.core.facts.get (by simp [claimRows]))
    (h.entry.core.facts.get (by simp [claimRows])) h.poised.next).2
  let bound := 2 ^ (c.iaBits - granuleBits c.tgx)
  let qs := ps.filter (fun n => decide (n < bound))
  have len : qs.length ≤ ps.length := List.length_filter_le _ _
  have pageLt : ∀ v : BitVec 64, pageNo c v < bound := fun v => pageNo_lt v geo.big
  let x := allowedOn declared kernel c .exec
  let w := fun n => allowedOn declared kernel c .write n && !(c.wxn && x n)
  let gp := fun n => fetchGuarded s (BitVec.ofNat 64 (n * 2 ^ granuleBits c.tgx))
  have wide : granuleBits c.tgx ≤ c.oaBits := by
    have r := h.room
    have g : granuleBits c.tgx ≤ 16 := by cases c.tgx <;> decide
    have : ¬ c.oaBits < 32 := fun lt => by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show min 48 c.oaBits ≤ 32 by omega)
      have := Nat.mul_pos (show 0 < 8 * ps.length + 1 by omega) (Nat.two_pow_pos (granuleBits c.tgx))
      omega
    omega
  have table := startTableOfBase h.entry h.cfg h.enabled h.base
  refine ⟨wd, qs, kind, gp, ?_⟩
  change RealStart E declared kernel s.regs._PC wd c qs kind w x gp s
  refine ⟨h.entry, h.poised, rfl, first, geo, settings, eight, table, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact of_decide_eq_true (List.mem_filter.mp hn).2
  · have := Nat.mul_le_mul_right (2 ^ granuleBits c.tgx) (show 8 * qs.length + 1 ≤ 8 * ps.length + 1 by omega)
    have := h.room
    omega
  · intro A
    refine ⟨cfg, old.replay.2.2.1, ?_, h.known, h.tagless, h.mayRead, ?_, ?_, ?_⟩
    · intro v hv lo
      obtain ⟨m, r⟩ := h.pages v hv lo
      exact ⟨List.mem_filter.mpr ⟨m, decide_eq_true (pageLt v)⟩, r⟩
    · intro v hv lo on
      have on : w (pageNo c v) = true := on
      simp only [w, Bool.and_eq_true] at on
      obtain ⟨u, hu, lu, e, al⟩ := allowedOn_iff.mp on.1
      exact h.uniform u v _ hu hv lu lo e al
    · intro v hv lo on
      obtain ⟨u, hu, lu, e, al⟩ := allowedOn_iff.mp (show allowedOn declared kernel c .exec (pageNo c v) = true from on)
      exact h.uniform u v _ hu hv lu lo e al
    · intro v lo out _ _
      have rv := range_low (L := places c qs A kind w x gp) settings lo out
      change fetchGuarded s v = fetchGuarded s (BitVec.ofNat 64 (pageNo c v * 2 ^ granuleBits c.tgx))
      have le : pageNo c v * 2 ^ granuleBits c.tgx ≤ v.toNat % 2 ^ c.iaBits := Nat.div_mul_le_self _ _
      have lt : v.toNat % 2 ^ c.iaBits < 2 ^ c.iaBits := Nat.mod_lt _ (Nat.two_pow_pos _)
      have top : 2 ^ c.iaBits ≤ 2 ^ 55 := Nat.pow_le_pow_right (by decide) (by omega)
      have nat : (BitVec.ofNat 64 (pageNo c v * 2 ^ granuleBits c.tgx)).toNat = pageNo c v * 2 ^ granuleBits c.tgx := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have ulo : (BitVec.ofNat 64 (pageNo c v * 2 ^ granuleBits c.tgx)).getLsbD 55 = false := by
        change Nat.testBit _ 55 = false
        rw [nat]; exact Nat.testBit_lt_two_pow (by omega)
      refine mark_page (cfg v lo) (cfg _ ulo) wide rv (by rw [nat]; omega) out
        (plainRange (by omega) (by rw [nat]; omega) _) ?_
      generalize pageNo c v = n at nat le ⊢
      unfold pageNo
      rw [nat, Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · intro p w' cw
    obtain ⟨al, st, bytes, ex⟩ := h.code p w' cw
    have low := good.low p w' cw
    have num : ∀ i < 4, (p + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
      intro i hi
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have lo : ∀ i < 4, (p + BitVec.ofNat 64 i).getLsbD 55 = false := fun i hi => Nat.testBit_lt_two_pow (num i hi)
    have dec : ∀ i < 4, TagClosed declared (p + BitVec.ofNat 64 i) := fun i hi => ⟨_, inside p w' cw i hi, rfl⟩
    refine ⟨al, st, bytes, ?_, ?_⟩
    · intro i hi
      have on : x (pageNo c (p + BitVec.ofNat 64 i)) = true := allowedOn_iff.mpr ⟨_, dec i hi, lo i hi, rfl, ex i hi⟩
      refine ⟨dec i hi, lo i hi, ?_⟩
      simp only [w, on, lo i hi]
      cases c.wxn <;> simp
    · intro i hi d hd
      rw [cfg _ (lo i hi)] at hd
      cases hd
      have r := (h.pages _ (dec i hi) (lo i hi)).2
      have n := num i hi
      rw [Nat.mod_eq_of_lt (by omega)] at r
      exact ⟨plainRange (by omega) r _, plainRange (by omega) r _⟩

open Interrupted (InRange)

/-- The Linux rights and contents in the all-present state. A lower-half
untagged declared byte needs no additional range check. For tagged
addresses the fetch and data checks can differ. -/
structure Ready (declared : BitVec 64 → Prop) (kernel : LinuxK) (s t : State) : Prop where
  regs : t.regs = s.regs
  plain : ∀ v, TagClosed declared v → v.toNat < 2 ^ 55 → ∀ fetch, InRange s v fetch
  read : ∀ v, TagClosed declared v → InRange s v false →
    ∃ p, el0ReadPA? t v = some p ∧ Cycle.BackedRam t p
  bytes : ∀ v, TagClosed declared v → InRange s v false →
    ∃ b, userMem t v = some b ∧ Interrupt.content kernel s v = some b
  write : ∀ v, TagClosed declared v → InRange s v false → ∀ d, cfgAt s v = some d →
    ((Leak.el0WritePA? t v).isSome = true ↔
      space.Allows kernel v .write ∧ (d.wxn = true → ¬ space.Allows kernel v .exec))
  fetch : ∀ v, TagClosed declared v → InRange s v true →
    ((el0FetchPA? t v).isSome = true ↔ space.Allows kernel v .exec)

variable {t : State} {v : BitVec 64}

/-- Directly usable for a declared untagged byte in a generated certificate. -/
theorem Ready.untagged (h : Ready declared kernel s t) (hv : declared v) (lo : v.toNat < 2 ^ 55) :
    (∃ p, el0ReadPA? t v = some p ∧ Cycle.BackedRam t p) ∧
    (∃ b, userMem t v = some b ∧ Interrupt.content kernel s v = some b) ∧
    (∀ d, cfgAt s v = some d → ((Leak.el0WritePA? t v).isSome = true ↔
      space.Allows kernel v .write ∧ (d.wxn = true → ¬ space.Allows kernel v .exec))) ∧
    ((el0FetchPA? t v).isSome = true ↔ space.Allows kernel v .exec) := by
  have dec : TagClosed declared v := ⟨v, hv, rfl⟩
  have rd := h.plain v dec lo false
  exact ⟨h.read v dec rd, h.bytes v dec rd, h.write v dec rd, h.fetch v dec (h.plain v dec lo true)⟩

theorem AbsentStart.allowed (h : AbsentStart E declared kernel c ps s)
    (hv : TagClosed declared v) (lo : v.getLsbD 55 = false) (a : AccessKind) :
    allowedOn declared kernel c a (pageNo c v) = true ↔ space.Allows kernel v a := by
  rw [allowedOn_iff]
  exact ⟨fun ⟨u, hu, lu, eq, al⟩ => h.uniform u v a hu hv lu lo eq al, fun al => ⟨v, hv, lo, rfl, al⟩⟩

theorem AbsentStart.ready (h : AbsentStart E declared kernel c ps s)
    (present : Interrupted.Present (TagClosed declared) kernel s t (writable c (writeOn declared kernel c))
      (executable c (writeOn declared kernel c) (allowedOn declared kernel c .exec))) :
    Ready declared kernel s t := by
  refine ⟨present.regs, ?_, present.read, ?_, ?_, ?_⟩
  · intro v hv lt fetch
    have lo : v.getLsbD 55 = false := Nat.testBit_lt_two_pow lt
    have bound := (h.pages v hv lo).2
    rw [Nat.mod_eq_of_lt (by omega)] at bound
    have := (sizes h.cfg).2.2
    exact ⟨lo, c, lowConfig h.cfg (by decide) v lo, plainRange (by omega) bound _⟩
  · intro v hv rv
    obtain ⟨b, eq⟩ := Option.isSome_iff_exists.mp (h.known v hv rv.1)
    exact ⟨b, (present.bytes v hv rv).trans eq, eq⟩
  · intro v hv rv d got
    rw [lowConfig h.cfg (by decide) v rv.1] at got
    cases got
    rw [present.write v hv rv, ← h.allowed hv rv.1 .write, ← h.allowed hv rv.1 .exec]
    unfold writable writeOn
    rw [rv.1]
    cases c.wxn <;> cases allowedOn declared kernel c .exec (pageNo c v) <;> simp
  · intro v hv rv
    rw [present.exec v hv rv, ← h.allowed hv rv.1 .exec]
    unfold executable writeOn
    rw [rv.1]
    cases c.wxn <;> cases allowedOn declared kernel c .exec (pageNo c v) <;> simp

/-- The ready witness is available without any certificate. -/
theorem AbsentStart.twin (h : AbsentStart E declared kernel c ps s) (good : E.Safe)
    (code : Interrupted.CodeIn E declared) :
    ∃ t, At E s.regs._PC t ∧ Interrupted.Twin launch declared kernel t s ∧ Ready declared kernel s t := by
  obtain ⟨_, _, _, _, real⟩ := h.real good code
  obtain ⟨t, start, same, present⟩ := real.twin (launch := launch)
  exact ⟨t, start, same, h.ready present⟩

/-- The certificate may rely on the declared bytes being present at the
twin, even if they are absent at the real start. -/
theorem AbsentStart.covered {fs : List Code} {steps : Nat} {fits : Nat → Prop} {Done : State → State → Prop}
    (h : AbsentStart E declared kernel c ps s)
    (cert : ∀ t, At E s.regs._PC t → Interrupted.Twin launch declared kernel t s → Ready declared kernel s t →
      Returns (planOf fs) (Interrupted.cleared E) t scope steps (Done t))
    (le : fits steps) (ok : retryable fs = true) (good : E.Safe) (low : E.ret.toNat < 2^55)
    (link : s.regs.gpr[30] = E.ret) (code : Interrupted.CodeIn E declared) (data : Interrupted.DataIn scope declared) :
    ∃ t, Interrupted.Twin launch declared kernel t s ∧
      Interrupted.CoveredFrom launch declared kernel E t s fits (Done t) := by
  obtain ⟨_, _, _, _, real⟩ := h.real good code
  exact real.covered (fun t start same p => cert t start same (h.ready p)) le ok good low link code data

end CertiFFI.Card.Entry.CallSafety.Claim
end
