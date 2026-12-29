module
public import CertiFFI.Card.Entry.CallSafety.PlatformStruct
public import CertiFFI.Card.Entry.CallSafety.PlatformInverse
public import CertiFFI.Card.Entry.Interrupted
public import CertiFFI.Card.Tests.State.SynCoreStart
public import CertiFFI.Card.Tests.State.W11.ReadableStart
public import IsaWitness.Base.Tools.InputDecide
public import OpenDoor.draw.Example
public import CertiFFI.Card.Entry.CallSafety.InterruptedClaim
public import CertiFFI.Card.Entry.CallSafety.RetryPlan
public import CertiFFI.Card.Interrupt.FetchAt
public import IsaWitness.Release.Instruction.Atomic.ReadBytePA

/-! `AccessOK` at the start states of the handbook, for every mapping that passes three checks. -/
@[expose] public noncomputable section
namespace OpenDoor.StartEntry
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Entry
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.ModelIface.Arch.L3A.Chain
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Standard
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

abbrev rd : Translate.Access := ⟨false, true, false, true⟩

/-- A valid entry of the table `p`: it takes no permission away from the entries below it; and if it names a page (level 3),
a program may read there, and it is ordinary memory. -/
def slotOpen (m : Mapping) (c : Cfg) (p : Nat × Nat) (a : Nat) : Bool :=
  let v := (readDesc m.tableByte c.ee a).toNat
  !v.testBit 0 || a < p.2 || p.2 + 4096 ≤ a || (field v 62 61 == 0 && (p.1 != 3 || (v.testBit 6 && !(c.attrs rd v).device)))

def openOK (m : Mapping) : Bool :=
  match cfgAt SynCore.base 0#64 with
  | none => false
  | some c => m.tabs.all fun p => m.keys.all (slotOpen m c p)

theorem low_cfg : (cfgAt SynCore.base 0#64).any (fun c => c.tbi && !c.tbid) = true := by decide +kernel
theorem upper_closed : (cfgAt SynCore.base 0xffff000000000000#64).any (fun c => c.epd || c.e0pd) = true := by decide +kernel

section Walk
variable {c : Cfg} {mem : Translate.PhysMem} {tabs : List (Nat × Nat)} {leaves : List Nat} (L : TreeLayoutData c mem tabs leaves)

include L in
theorem noTablePerms (ap : ∀ p ∈ tabs, ∀ a, p.2 ≤ a → a < p.2 + 4096 → a % 8 = 0 →
      (readDesc mem c.ee a).toNat.testBit 0 = true → field (readDesc mem c.ee a).toNat 62 61 = 0)
    (x : BitVec 64) (fuel l p : Nat) (hp : (l, p) ∈ tabs) (t : TablePerms) (ht : t.apTable = 0)
    {l' a : Nat} {d : BitVec 64} {t' : TablePerms} (ok : (c.walkFrom mem x fuel l p t).2 = .ok (l', a, d, t')) : t'.apTable = 0 := by
  induction fuel generalizing l p t with
  | zero => simp [Cfg.walkFrom] at ok
  | succ fuel ih =>
    obtain ⟨hl, ha⟩ := L.tabOk _ hp
    change l ≤ 3 at hl
    obtain ⟨lo, hi, h8⟩ := descAddr_in L.g4 L.ia48 hl ha x
    simp only [Cfg.walkFrom] at ok
    split at ok
    · contradiction
    by_cases valid : (readDesc mem c.ee (c.descAddr l p x)).toNat.testBit 0 = true
    · by_cases lt : l < 3
      · obtain ⟨bit, next⟩ := L.table _ hp lt _ lo hi h8 valid
        have ne : (l != 3) = true := by simp; omega
        simp only [valid, bit, ne, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_self, ite_true] at ok
        refine ih _ _ next _ ?_ ok
        split
        · exact ht
        · simp only [TablePerms.add, ht, ap _ hp _ lo hi h8 valid]; rfl
      · have eq : l = 3 := by omega
        subst l
        simp only [valid, Bool.not_true, Bool.false_eq_true, ite_false, bne_self_eq_false, Bool.and_false] at ok
        split at ok <;> try contradiction
        repeat' first | contradiction | split at ok
        cases ok
        exact ht
    · simp [valid] at ok

/-- The walk reads only bits 0 to 47 of the address. -/
theorem field_low {x y hi lo : Nat} (h : x % 2 ^ 48 = y % 2 ^ 48) (le : hi + 1 ≤ 48) : field x hi lo = field y hi lo := by
  by_cases g : lo ≤ hi + 1
  · have e (z : Nat) : field z hi lo = z % 2 ^ 48 % 2 ^ (hi + 1) / 2 ^ lo := by
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le), field, Nat.shiftRight_eq_div_pow,
        show 2 ^ (hi + 1) = 2 ^ lo * 2 ^ (hi + 1 - lo) by rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul_right_div_self]
    rw [e, e, h]
  · have z : hi + 1 - lo = 0 := by omega
    simp [field, z, Nat.mod_one]

include L in
theorem walkSame {x y : BitVec 64} (h : x.toNat % 2 ^ 48 = y.toNat % 2 ^ 48) (fuel l p : Nat) (hl : l ≤ 3) (t : TablePerms) :
    c.walkFrom mem x fuel l p t = c.walkFrom mem y fuel l p t := by
  have addr (l p : Nat) (hl : l ≤ 3) : c.descAddr l p x = c.descAddr l p y := by
    simp only [Cfg.descAddr, L.g4, granuleBits, stride, startLevel0 L.g4 L.ia48, L.ia48]
    rw [field_low h (by split <;> omega)]
  have out (l b d : Nat) (hl : l ≤ 3) : c.outputAddr l b d x = c.outputAddr l b d y := by
    have small : 12 + (12 - 3) * (3 - l) + (if c.contiguous l d then 4 else 0) ≤ 48 := by split <;> omega
    simp only [Cfg.outputAddr, L.g4, granuleBits, stride, contiguousLog]
    rw [← Nat.mod_mod_of_dvd x.toNat (Nat.pow_dvd_pow 2 small), h, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 small)]
  induction fuel generalizing l p t with
  | zero => rfl
  | succ fuel ih =>
    simp only [Cfg.walkFrom, addr l p hl, out l _ _ hl]
    by_cases e : l = 3
    · subst e; simp
    · simp only [ih (l + 1) _ (by omega)]

include L in
theorem outSame {x y : BitVec 64} (h : x.toNat % 2 ^ 48 = y.toNat % 2 ^ 48) {l : Nat} (b e : Nat) (hl : l ≤ 3) :
    c.outputAddr l b e x = c.outputAddr l b e y := by
  have small : 12 + (12 - 3) * (3 - l) + (if c.contiguous l e then 4 else 0) ≤ 48 := by split <;> omega
  simp only [Cfg.outputAddr, L.g4, granuleBits, stride, contiguousLog]
  rw [← Nat.mod_mod_of_dvd x.toNat (Nat.pow_dvd_pow 2 small), h, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 small)]
end Walk

theorem one_of {r : Result} {p : Nat} {u : Option LeafUpdate} (h : okResult r = some (p, u)) :
    ∃ at' ng gp, r.alts = [⟨.ok p at' ng gp, u⟩] := by
  unfold okResult at h
  split at h
  · rename_i q at' ng gp v he
    cases h
    exact ⟨_, _, _, he⟩
  · cases h

variable [d : SynCore.Input] {m : Mapping} {entry : BitVec 64}

/-- What a successful translation of an address says, whatever the kind of access. -/
theorem translates (hm : m.checked = true) (ho : openOK m = true) {v : BitVec 64} {c : Cfg} {acc : Translate.Access} {p : Nat} {u : Option LeafUpdate}
    (hc : cfgAt (state m entry) v = some c) (h : okResult (translate c (memOf (state m entry)) acc v) = some (p, u)) :
    v.getLsbD 55 = false ∧ v.toNat % 2 ^ 56 < 2 ^ 48 ∧
    (∃ r l a e t, c.walkFrom m.tableByte v 4 0 c.tableBase0 {} = (r, .ok (l, a, e, t)) ∧ p = c.outputAddr l (c.leafBase l e.toNat) e.toNat v) ∧
    ∃ u' at' ng gp, (translate c (memOf (state m entry)) rd v).alts = [⟨.ok p at' ng gp, u'⟩] ∧ at'.device = false := by
  have half : v.getLsbD 55 = false := by
    cases hv : v.getLsbD 55 with
    | false => rfl
    | true =>
      have t := upper_closed
      rw [Mapping.cfg, SvebViewKeep.cfgAt_sameHalf _ v 0xffff000000000000#64 (hv.trans (by decide))] at hc
      rw [hc] at t
      obtain ⟨_, _, _, eq⟩ := one_of h
      obtain ⟨r, l, a, e, t', good, _, _⟩ := ok_alt_src (by rw [eq]; exact List.mem_singleton_self _) rfl
      simp only [Option.any_some, Bool.or_eq_true] at t
      simp only [Bool.or_eq_true, not_or] at good
      exact absurd t (by simp [good.1.1, good.2])
  have zero : cfgAt SynCore.base 0#64 = some c := by
    rw [← hc, Mapping.cfg]; exact (SvebViewKeep.cfgAt_sameHalf _ v 0#64 half).symm
  have tags := low_cfg
  rw [zero] at tags
  simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at tags
  have ok := hm
  simp only [Mapping.checked, Bool.and_eq_true] at ok
  have tree := ok.1.2
  rw [zero] at tree
  have L := Mapping.tableLayout (c := c) hm tree
  have slots : ∀ p ∈ m.tabs, ∀ a, p.2 ≤ a → a < p.2 + 4096 → a % 8 = 0 → (readDesc m.tableByte c.ee a).toNat.testBit 0 = true →
      field (readDesc m.tableByte c.ee a).toNat 62 61 = 0 ∧ (p.1 = 3 → (readDesc m.tableByte c.ee a).toNat.testBit 6 = true ∧
        (c.attrs rd (readDesc m.tableByte c.ee a).toNat).device = false) := by
    intro p hp a lo hi al valid
    have key : a ∈ m.keys := by
      refine Classical.byContradiction fun no => ?_
      rw [Mapping.emptyDesc al no] at valid; cases valid
    simp only [openOK, zero, List.all_eq_true] at ho
    have s := ho p hp a key
    simp only [slotOpen, valid, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true', bne_iff_ne] at s
    rcases s with (s | s) | s
    · omega
    · omega
    · exact ⟨s.1, fun e => s.2.resolve_left (fun no => no e)⟩
  rw [Mapping.walk hm hc] at h ⊢
  obtain ⟨_, _, _, eq⟩ := one_of h
  obtain ⟨r, l, a, e, t, good, hw, alt⟩ := ok_alt_src (by rw [eq]; exact List.mem_singleton_self _) rfl
  simp only [okAltOf, Alt.mk.injEq, Outcome.ok.injEq] at alt
  have hw0 := hw
  rw [startLevel0 L.g4 L.ia48] at hw0
  have apart := noTablePerms L (fun p hp a lo hi al valid => (slots p hp a lo hi al valid).1) v 4 0 _ L.root {} rfl
    (l' := l) (a := a) (d := e) (t' := t) (congrArg Prod.snd hw0)
  obtain ⟨rfl, ⟨q, hq, l3, lo, hi, al⟩, rfl, valid⟩ := (walk_good L v).2 l a e t (by rw [hw])
  obtain ⟨six, normal⟩ := (slots q hq a lo hi al valid).2 l3
  have range : c.vaOutOfRange rd v = c.vaOutOfRange acc v := by simp [Cfg.vaOutOfRange, Cfg.addrTop, tags.2]
  have good' : (c.epd || c.vaOutOfRange rd v || c.e0pd) = false := by rw [range]; exact Bool.eq_false_iff.mpr good
  have small : v.toNat % 2 ^ 56 < 2 ^ 48 := by
    have valid' : c.vaOutOfRange rd v = false := by
      simp only [Bool.or_eq_false_iff] at good'; exact good'.1.2
    have hu : upperHalf v = false := half
    simp [Cfg.vaOutOfRange, Cfg.addrTop, tags.1, L.ia48, hu, field, Nat.shiftRight_eq_div_pow] at valid'
    omega
  have readable : (c.el0Perms t (readDesc m.tableByte c.ee a).toNat).r = true := by
    generalize (readDesc m.tableByte c.ee a).toNat = n at six
    have odd : field n 7 6 % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at six
      simp only [decide_eq_true_eq] at six
      simp only [field, Nat.shiftRight_eq_div_pow]; omega
    have lt : field n 7 6 < 4 := Nat.mod_lt _ (by decide)
    have cases' : field n 7 6 = 1 ∨ field n 7 6 = 3 := by omega
    rcases cases' with g | g <;> cases hd : c.dbmWritable n <;> simp [Cfg.el0Perms, g, hd, apart]
  refine ⟨half, small, ⟨r, 3, a, _, t, hw0, alt.1.1⟩, ?_⟩
  refine ⟨leafUpdate a (readDesc m.tableByte c.ee a) c.ha false, _, (readDesc m.tableByte c.ee a).toNat.testBit 11, (readDesc m.tableByte c.ee a).toNat.testBit 50, ?_, normal⟩
  rw [alt.1.1]
  simp [translate, good', hw, readable]

theorem seen (hm : m.checked = true) (ho : openOK m = true) {v : BitVec 64} {p : Nat} (tr : EntryY.translated (state m entry) v p) :
    v.getLsbD 55 = false ∧ v.toNat % 2 ^ 56 < 2 ^ 48 ∧ el0ReadPA? (state m entry) v = some p ∧
    ∃ c, cfgAt SynCore.base 0#64 = some c ∧
      (∃ r l a e t, c.walkFrom m.tableByte v 4 0 c.tableBase0 {} = (r, .ok (l, a, e, t)) ∧ p = c.outputAddr l (c.leafBase l e.toNat) e.toNat v) ∧
      ∃ t at', readTranslation (state m entry) v = some t ∧ okAttrs t = some (p, at') ∧ at'.device = false := by
  have any : ∃ c acc u, cfgAt (state m entry) v = some c ∧ okResult (translate c (memOf (state m entry)) acc v) = some (p, u) := by
    rcases tr with h | h | h
    · unfold el0ReadPA? at h
      cases hc : cfgAt (state m entry) v with
      | none => simp [hc] at h
      | some c =>
        simp only [hc, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨⟨q, u⟩, e, rfl⟩ := h
        exact ⟨c, _, u, rfl, e⟩
    · unfold IsaWitness.Std.Leak.el0WritePA? el0Write? at h
      cases hc : cfgAt (state m entry) v with
      | none => simp [hc] at h
      | some c =>
        simp only [hc, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, u⟩, e, rfl⟩ := h
        exact ⟨c, _, u, rfl, e⟩
    · unfold el0FetchPA? at h
      cases hc : cfgAt (state m entry) v with
      | none => simp [hc] at h
      | some c =>
        simp only [hc, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨⟨q, u⟩, e, rfl⟩ := h
        exact ⟨c, _, u, rfl, e⟩
  obtain ⟨c, acc, u, hc, h⟩ := any
  obtain ⟨half, small, walk, u', at', ng, gp, alts, normal⟩ := translates hm ho hc h
  refine ⟨half, small, ?_, c, ?_, walk, translate c (memOf (state m entry)) rd v, at', ?_, ?_, normal⟩
  · simp [el0ReadPA?, hc, okResult, alts]
  · rw [← hc, Mapping.cfg]; exact (SvebViewKeep.cfgAt_sameHalf _ v 0#64 half).symm
  · simp [readTranslation, IsaWitness.Std.UserTranslation.readTranslation, hc]
  · simp [okAttrs, IsaWitness.Std.UserTranslation.okAttrs, alts]

/-- `Mapping.noAlias` for any address of the lower half, also with a tag in its top byte. -/
theorem noAliasAt (h : m.inverseOK = true) (v : BitVec 64) (half : v.getLsbD 55 = false) : IsaWitness.Release.Export.KitMem.WriteNoAlias (state m entry) v 1 := by
  unfold Mapping.inverseOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hm, inv⟩ := h
  have ok := hm
  simp only [Mapping.checked, Bool.and_eq_true] at ok
  have tree := ok.1.2
  have tags := low_cfg
  cases hc : cfgAt SynCore.base 0#64 with
  | none => rw [hc] at tree; cases tree
  | some c =>
    rw [hc] at tree inv tags
    simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at tags
    have L := Mapping.tableLayout (c := c) hm tree
    change (decide (m.label c.tableBase0 = 0) && m.tabs.all fun p => m.keys.all (m.edgeOK c p)) = true at inv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at inv
    have step : ∀ p ∈ m.tabs, ∀ a, p.2 ≤ a → a < p.2 + 4096 → a % 8 = 0 →
        (readDesc m.tableByte c.ee a).toNat.testBit 0 = true →
        m.label (if p.1 < 3 then c.nextTable (readDesc m.tableByte c.ee a).toNat else
          c.leafBase 3 (readDesc m.tableByte c.ee a).toNat) = m.label p.2 * 512 + (a - p.2) / 8 := by
      intro p hp a lo hi al hv
      by_cases ha : a ∈ m.keys
      · simpa only [Mapping.edgeOK, hv, lo, hi, and_self, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] using inv.2 p hp a ha
      · rw [Mapping.emptyDesc al ha] at hv; cases hv
    have lower : ∀ j < 1, (v + BitVec.ofNat 64 j).getLsbD 55 = false := by
      intro j hj
      obtain rfl : j = 0 := by omega
      simpa using half
    have same : ∀ x : BitVec 64, x.getLsbD 55 = false → cfgAt (state m entry) x = some c := by
      intro x hx
      rw [SvebViewKeep.cfgAt_sameHalf (state m entry) x 0#64 hx, Mapping.cfg, hc]
    refine TreeInverse.noAliasTagged m.label _ (Mapping.layout hm) (Mapping.apart hm) ?_ v 1 lower
    intro x pa c' alt attrs ng gp hx hx' ha good
    rw [same x hx] at hx'
    cases hx'
    rw [Mapping.walk hm (same x hx)] at ha
    exact TreeInverse.decodeTagged L m.label step inv.1 tags.1 hx ha good

/-- A record of Linux whose regions are the pages that are mapped, with the permissions they have. The rest of the record is free. -/
def kernelOf (k : LinuxK) (s : State) : LinuxK := { k with regions := fun v => (userMap s v).map fun e => ⟨e.perms, .anon⟩ }

theorem access (hm : m.checked = true) (hi : m.inverseOK = true) (ho : openOK m = true) (F : VA → Prop) (k : LinuxK) :
    EntryY.AccessOK F (kernelOf k (state m entry)) (state m entry) := by
  have region {v : VA} {p : Nat} (tr : EntryY.translated (state m entry) v p) :
      ∃ e, userMap (state m entry) v = some e ∧ e.pa = p ∧ e.attrs.device = false ∧
        e.perms = ⟨(el0ReadPA? (state m entry) v).isSome, (el0Write? (state m entry) v).isSome, (el0FetchPA? (state m entry) v).isSome⟩ := by
    obtain ⟨_, _, _, _, _, _, t, a, h1, h2, h3⟩ := seen hm ho tr
    have same : (some t).filter (fun u => (okAttrs u).isSome) = some t := by simp [h2]
    unfold userMap
    rw [h1, same]
    simp [h2, h3]
  have ram {v : VA} {p : Nat} (tr : EntryY.translated (state m entry) v p) : BackedRam (state m entry) p := by
    obtain ⟨_, _, _, c, _, _, t, a, h1, h2, _⟩ := seen hm ho tr
    unfold readTranslation IsaWitness.Std.UserTranslation.readTranslation at h1
    cases hc : cfgAt (state m entry) v with
    | none => simp [hc] at h1
    | some c' =>
      simp only [hc, Option.map_some, Option.some.injEq] at h1
      subst h1
      unfold okAttrs IsaWitness.Std.UserTranslation.okAttrs at h2
      split at h2
      · rename_i q at' ng gp u he
        cases h2
        have back := ((Mapping.dataBacked hm entry).pageBacked v c' hc rd rfl _ (by rw [he]; exact List.mem_singleton_self _) _ _ _ _ rfl).2 (p % 4096) (Nat.mod_lt _ (by decide))
        rwa [pageBase, Nat.div_add_mod'] at back
      · cases h2
  have byte {v : VA} {p : Nat} (tr : EntryY.translated (state m entry) v p) : userMem (state m entry) v = (state m entry).mem.get? p :=
    IsaWitness.Release.Instruction.Atomic.el0ReadByte_of_pa (Mapping.disjoint hm entry) (seen hm ho tr).2.2.1 (ram tr).2
  have apartFrom {v : VA} (half : v.getLsbD 55 = false) : IsaWitness.Release.Export.KitMem.WriteNoAlias (state m entry) v 1 := noAliasAt hi v half
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v p _ h
    obtain ⟨e, he, _, _, perms⟩ := region (.inl h)
    exact ⟨⟨_, by simp [space, kernelOf, he]; rfl, by simp [perms, h]⟩, byte (.inl h)⟩
  · intro v p _ h
    obtain ⟨e, he, _, _, perms⟩ := region (.inr (.inr h))
    exact ⟨_, by simp [space, kernelOf, he]; rfl, by simp [perms, h]⟩
  · intro v p _ h
    obtain ⟨e, he, _, _, perms⟩ := region (.inr (.inl h))
    have some' : (el0Write? (state m entry) v).isSome := by
      unfold IsaWitness.Std.Leak.el0WritePA? at h
      cases g : el0Write? (state m entry) v with
      | none => simp [g] at h
      | some _ => rfl
    exact ⟨_, by simp [space, kernelOf, he]; rfl, by simp [perms, some']⟩
  · intro v p _ tr
    obtain ⟨e, he, pa, dev, _⟩ := region tr
    refine ⟨ram tr, ?_, e, he, pa, dev⟩
    show (userMem (state m entry) v <|> _) = _
    obtain ⟨b, some'⟩ := Option.isSome_iff_exists.mp (ram tr).1
    rw [byte tr, some']; rfl
  · intro v w p _ write low tr
    have a := seen hm ho (.inr (.inl write))
    have b := seen hm ho tr
    obtain ⟨j, hj, eq⟩ := (apartFrom a.1).1 w low 0 (by decide) p (by simpa using a.2.2.1) b.2.2.1
    have z : j = 0 := by omega
    subst z
    have nat := congrArg BitVec.toNat eq
    simp only [IsaWitness.Release.Export.KitMem.untag, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat] at nat
    show v.toNat % 2 ^ 56 = w.toNat % 2 ^ 56
    have cut (x : Nat) : x &&& (0x00ffffffffffffff % 2 ^ 64) = x % 2 ^ 56 := by
      rw [show 0x00ffffffffffffff % 2 ^ 64 = 2 ^ 56 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    rw [cut, cut] at nat
    have := v.isLt
    omega
  · intro v w p q _ tag a b
    obtain ⟨_, _, _, c, hc, ⟨r, l, a', e, t, hw, rfl⟩, _⟩ := seen hm ho a
    obtain ⟨_, _, _, c', hc', ⟨r', l', a'', e', t', hw', rfl⟩, _⟩ := seen hm ho b
    have eq : c = c' := Option.some.inj (hc.symm.trans hc')
    subst eq
    have ok := hm
    simp only [Mapping.checked, Bool.and_eq_true] at ok
    have tree := ok.1.2
    rw [hc] at tree
    have L := Mapping.tableLayout (c := c) hm tree
    have same : v.toNat % 2 ^ 48 = w.toNat % 2 ^ 48 := by
      have : v.toNat % 2 ^ 56 = w.toNat % 2 ^ 56 := tag
      omega
    rw [walkSame L same 4 0 _ (by decide)] at hw
    rw [hw'] at hw
    cases hw
    obtain ⟨rfl, _⟩ := (walk_good L w).2 _ _ _ _ (by rw [startLevel0 L.g4 L.ia48, hw'])
    exact outSame L same _ _ (by decide)
  · intro v p half tr y c' hc acc a' ha i hi' eq
    exact (apartFrom half).2.1 0 (by decide) p (by simpa using (seen hm ho tr).2.2.1) y c' acc hc a' ha ⟨by omega, by omega⟩

section Rest
open CertiFFI.Card.Tests.State IsaWitness.Release.Export.Assumptions IsaWitness.Chip IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
variable (m : Mapping) (entry : BitVec 64)
/-- The state is a core of the GB10: only CTR_EL0, CNTFRQ_EL0 and user registers differ from `W11.st`, where the library proves it. -/
theorem core : OnCore (state m entry) := by
  obtain ⟨i, ⟨a, b, f⟩, _⟩ := W11.matchesGb10
  exact ⟨i, a, b, f⟩

theorem chip : ChipPremises (seeReset (state m entry)) := by
  rw [Mapping.reset]
  have c := SynCore.Placed.chip entry
  exact ⟨c.aa64el0, c.noAArch32Above, c.implementationParameters, c.securityEncoding, c.census, c.intCfg, c.nonSecure,
    c.gcsEnRes0, c.ls64Dep, c.noMteStoreOnly, c.mte4PAuth2, c.el3SysTrapRes0⟩

theorem os (hm : m.checked = true) : OsMaintainedPremises (seeReset (state m entry)) := by
  rw [Mapping.reset]; exact m.maintained entry hm

theorem entryRun : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset (state m entry)) := by
  rw [Mapping.reset]; exact m.entryRun entry

private theorem regimeB : (match Translate.runVal (TranslationRegime EL0) (state m entry) with
    | some .Regime_EL20 => true | _ => false) = true := by input_decide

theorem host : HostCfg (seeReset (state m entry)) := by
  rw [Mapping.reset]
  refine ⟨?_, by input_decide, by input_decide⟩
  have h := regimeB m entry
  cases hr : Translate.runVal (TranslationRegime EL0) (state m entry) with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; cases r <;> first | rfl | cases h

end Rest

/-- All conditions of `Interrupted.Entry` hold at a start state of the handbook, for any declared memory and any record `k` of Linux
whose regions are the mapped pages. -/
theorem entryHolds (hm : m.checked = true) (hi : m.inverseOK = true) (ho : openOK m = true) (P : VA → Prop) (k : LinuxK) :
    Interrupted.Entry P (kernelOf k (state m entry)) (state m entry) where
  core := core m entry
  chip := chip m entry
  os := os m entry hm
  «run» := entryRun m entry
  host := host m entry
  access := access hm hi ho _ k
end OpenDoor.StartEntry

namespace OpenDoor.draw.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Interrupt.Entry
set_option maxRecDepth 20000
theorem ok1 : mapping.checked = true := by decide +kernel
theorem ok2 : mapping.inverseOK = true := by decide +kernel
theorem ok3 : OpenDoor.StartEntry.openOK mapping = true := by decide +kernel
theorem entry (P : OSWitness.Machine.VA → Prop) (k : OSWitness.Linux.LinuxK) :
    Interrupted.Entry P (OpenDoor.StartEntry.kernelOf k start) start :=
  OpenDoor.StartEntry.entryHolds (d := args) (m := mapping) (entry := 268437472#64) ok1 ok2 ok3 P k
end OpenDoor.draw.Example
end
