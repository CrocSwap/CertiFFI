/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput

/-! An example call with large structs. `outputOK` walks the translation tables for every byte, and Lean's kernel does that for some hundred bytes only.
Two addresses in one page have the same walk, and the results differ by the distance (`translate_page`), so one walk for each page is enough
(`output_of_pages`). The first section repeats lemmas that are private in IsaWitness (PageOrigin.lean). -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
namespace Mapping

/-! ## 1. One page, one walk -/
private theorem granuleBits_ge_12'' (g : TGx) : 12 ≤ granuleBits g := by
  cases g <;> decide

private theorem same_page_testBit {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) {k : Nat} (hk : 12 ≤ k) :
    (BitVec.ofNat 64 (va.toNat + i)).toNat.testBit k = va.toNat.testBit k := by
  have hlt : va.toNat + i < 2 ^ 64 := by
    have hv := va.isLt
    have : 2 ^ 64 = 4096 * 2 ^ 52 := by decide
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdiv : (va.toNat + i) / 4096 = va.toNat / 4096 := by omega
  have hsh : (va.toNat + i) >>> 12 = va.toNat >>> 12 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact hdiv
  have htb := congrArg (fun n => n.testBit (k - 12)) hsh
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, show 12 + (k - 12) = k by omega] at htb
  exact htb

private theorem same_page_field {va : BitVec 64} {i hi lo : Nat}
    (hpage : va.toNat % 4096 + i < 4096) (hlo : 12 ≤ lo) :
    field (BitVec.ofNat 64 (va.toNat + i)).toNat hi lo = field va.toNat hi lo := by
  unfold field
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hj : j < hi + 1 - lo
  · simp only [hj, decide_true, Bool.true_and]
    exact same_page_testBit hpage (by omega)
  · simp [hj]

private theorem same_page_descAddr (c : Cfg) (level base : Nat) {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) :
    c.descAddr level base (BitVec.ofNat 64 (va.toNat + i)) = c.descAddr level base va := by
  unfold Cfg.descAddr
  have hg : 12 ≤ granuleBits c.tgx := granuleBits_ge_12'' c.tgx
  dsimp only
  rw [same_page_field hpage (by omega)]

private theorem outputAddr_mod4096 (c : Cfg) (level base d : Nat) (va : BitVec 64) :
    c.outputAddr level base d va % 4096 = va.toNat % 4096 := by
  unfold Cfg.outputAddr
  dsimp only
  generalize hmsb_def : granuleBits c.tgx + stride c.tgx * (3 - level) +
    (if c.contiguous level d = true then contiguousLog c.tgx level else 0) = msb
  have hmsb : 12 ≤ msb := by
    have hg : 12 ≤ granuleBits c.tgx := granuleBits_ge_12'' c.tgx; omega
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow (j := 12), Nat.testBit_mod_two_pow (j := 12)]
  by_cases hk : k < 12
  · simp only [hk, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft,
      show ¬(msb ≤ k) by omega, decide_false, Bool.false_and, Bool.false_or,
      Nat.testBit_mod_two_pow, show k < msb by omega]
  · simp [hk]

private theorem same_page_outputAddr (c : Cfg) (level base d : Nat) {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) :
    c.outputAddr level base d (BitVec.ofNat 64 (va.toNat + i)) =
      c.outputAddr level base d va + i := by
  unfold Cfg.outputAddr
  dsimp only
  generalize hmsb_def : granuleBits c.tgx + stride c.tgx * (3 - level) +
    (if c.contiguous level d = true then contiguousLog c.tgx level else 0) = msb
  have hmsb : 12 ≤ msb := by
    have hg : 12 ≤ granuleBits c.tgx := granuleBits_ge_12'' c.tgx
    omega
  have hlt : va.toNat + i < 2 ^ 64 := by
    have hv := va.isLt
    have : 2 ^ 64 = 4096 * 2 ^ 52 := by decide
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdvd : 4096 ∣ 2 ^ msb := by
    change 2 ^ 12 ∣ 2 ^ msb
    exact Nat.pow_dvd_pow 2 hmsb
  have hmod : (va.toNat + i) % 2 ^ msb = va.toNat % 2 ^ msb + i := by
    obtain ⟨q, hq⟩ := hdvd
    have hqpos : 0 < q := by
      have : 0 < 2 ^ msb := Nat.two_pow_pos msb
      omega
    have hmodmul : ∀ n : Nat, n % (4096 * q) = 4096 * ((n / 4096) % q) + n % 4096 := by
      intro n
      have h1 := Nat.div_add_mod n (4096 * q)
      have h2 := Nat.div_add_mod n 4096
      have h3 := Nat.div_add_mod (n / 4096) q
      rw [Nat.div_div_eq_div_mul] at h3
      have hlt : 4096 * ((n / 4096) % q) + n % 4096 < 4096 * q := by
        have ha : (n / 4096) % q < q := Nat.mod_lt _ hqpos
        have hb : n % 4096 < 4096 := Nat.mod_lt _ (by decide)
        have : 4096 * ((n / 4096) % q + 1) ≤ 4096 * q := Nat.mul_le_mul_left 4096 ha
        omega
      have heq : n = (4096 * q) * (n / (4096 * q)) + (4096 * ((n / 4096) % q) + n % 4096) := by
        have : 4096 * (n / 4096) = 4096 * (q * (n / (4096 * q)) + (n / 4096) % q) := congrArg (4096 * ·) h3.symm
        rw [Nat.mul_add, ← Nat.mul_assoc] at this
        omega
      omega
    have h1 := hmodmul va.toNat
    have h2 := hmodmul (va.toNat + i)
    rw [hq, h1, h2]
    have hd : (va.toNat + i) / 4096 = va.toNat / 4096 := by omega
    have hm : (va.toNat + i) % 4096 = va.toNat % 4096 + i := by omega
    rw [hd, hm]; omega
  rw [hmod]
  have hor_add : ∀ (hi lo : Nat), lo < 2 ^ msb → (hi <<< msb) ||| lo = (hi <<< msb) + lo := by
    intro hi lo hlo
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < msb
    · have hadd : ((hi <<< msb) + lo).testBit k = lo.testBit k := by
        rw [Nat.shiftLeft_eq]
        have : (hi * 2 ^ msb + lo) % 2 ^ msb = lo := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
        have htb := congrArg (fun n => n.testBit k) this
        rw [Nat.testBit_mod_two_pow] at htb
        simpa [hk] using htb
      simp [show ¬(msb ≤ k) by omega, hadd]
    · have hlo0 : lo.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))
      have hadd : ((hi <<< msb) + lo).testBit k = hi.testBit (k - msb) := by
        rw [Nat.shiftLeft_eq]
        have : (hi * 2 ^ msb + lo) / 2 ^ msb = hi := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos msb), Nat.div_eq_of_lt hlo, Nat.add_zero]
        have htb := congrArg (fun n => n.testBit (k - msb)) this
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
            show msb + (k - msb) = k by omega] at htb
        exact htb
      simp [show msb ≤ k by omega, hlo0, hadd]
  have hlo1 : va.toNat % 2 ^ msb < 2 ^ msb := Nat.mod_lt _ (Nat.two_pow_pos msb)
  have hlo2 : va.toNat % 2 ^ msb + i < 2 ^ msb := by
    rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos msb)
  rw [hor_add _ _ hlo2, hor_add _ _ hlo1]
  omega

private theorem same_page_oaOutOfRange (c : Cfg) (level base d : Nat) {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) (hoa : 12 ≤ c.oaBits) :
    c.oaOutOfRange (c.outputAddr level base d (BitVec.ofNat 64 (va.toNat + i))) =
    c.oaOutOfRange (c.outputAddr level base d va) := by
  rw [same_page_outputAddr c level base d hpage]
  unfold Cfg.oaOutOfRange
  have hmod := outputAddr_mod4096 c level base d va
  have hdiv : (c.outputAddr level base d va + i) / 2 ^ c.oaBits =
      c.outputAddr level base d va / 2 ^ c.oaBits := by
    have hdvd : 4096 ∣ 2 ^ c.oaBits := by
      change 2 ^ 12 ∣ 2 ^ c.oaBits; exact Nat.pow_dvd_pow 2 hoa
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1; omega
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]

private theorem same_page_walkFrom (c : Cfg) (m : PhysMem) {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) (hoa : 12 ≤ c.oaBits) :
    ∀ (fuel level base : Nat) (t : TablePerms),
      c.walkFrom m (BitVec.ofNat 64 (va.toNat + i)) fuel level base t =
      c.walkFrom m va fuel level base t
  | 0, _, _, _ => rfl
  | fuel + 1, level, base, t => by
    unfold Cfg.walkFrom
    dsimp only
    rw [same_page_descAddr c level base hpage]
    split
    · rfl
    · split
      · rfl
      · split
        · rw [same_page_walkFrom c m hpage hoa fuel (level + 1) _ _]
        · split
          · rw [same_page_oaOutOfRange c level _ _ hpage hoa]
          · rfl

private theorem same_page_vaOutOfRange (c : Cfg) (ac : Access) {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) (hia : 12 ≤ c.iaBits) :
    c.vaOutOfRange ac (BitVec.ofNat 64 (va.toNat + i)) = c.vaOutOfRange ac va := by
  unfold Cfg.vaOutOfRange upperHalf
  have h55 : (BitVec.ofNat 64 (va.toNat + i)).getLsbD 55 = va.getLsbD 55 := by
    change (BitVec.ofNat 64 (va.toNat + i)).toNat.testBit 55 = va.toNat.testBit 55
    exact same_page_testBit hpage (by omega)
  dsimp only
  split
  · rfl
  · rw [h55, same_page_field hpage hia]

/-- The same result, `k` bytes further on. -/
def shifted (k : Nat) (r : Result) : Result :=
  { r with alts := r.alts.map fun a => match a.outcome with
      | .ok pa at_ ng gp => { a with outcome := .ok (pa + k) at_ ng gp }
      | .fault _ _ => a }

theorem translate_page (c : Cfg) (m : PhysMem) (ac : Access) {va : BitVec 64} {k : Nat} (page : va.toNat % 4096 + k < 4096)
    (ia : 12 ≤ c.iaBits) (oa : 12 ≤ c.oaBits) : translate c m ac (BitVec.ofNat 64 (va.toNat + k)) = shifted k (translate c m ac va) := by
  unfold translate
  rw [same_page_vaOutOfRange c ac page ia, same_page_walkFrom c m page oa]
  split
  · rfl
  · generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = w
    rcases w with ⟨reads, _ | ⟨level, a, d, t⟩⟩
    · rfl
    · dsimp only
      rw [same_page_outputAddr c level _ _ page]
      unfold shifted
      dsimp only
      congr 1
      repeat' split
      all_goals simp_all

theorem okResult_shifted (k : Nat) (r : Result) : okResult (shifted k r) = (okResult r).map fun p => (p.1 + k, p.2) := by
  rcases r with ⟨reads, leaf, alts, rest⟩
  match alts with
  | [] => rfl
  | [⟨.ok _ _ _ _, _⟩] => rfl
  | [⟨.fault _ _, _⟩] => rfl
  | ⟨.ok _ _ _ _, _⟩ :: _ :: _ => rfl
  | ⟨.fault _ _, _⟩ :: _ :: _ => rfl
theorem okGuarded_shifted (k : Nat) (r : Result) :
    okGuarded (shifted k r) = okGuarded r := by
  rcases r with ⟨reads, leaf, alts, rest⟩
  match alts with
  | [] => rfl
  | [⟨.ok _ _ _ _, _⟩] => rfl
  | [⟨.fault _ _, _⟩] => rfl
  | ⟨.ok _ _ _ _, _⟩ :: _ :: _ => rfl
  | ⟨.fault _ _, _⟩ :: _ :: _ => rfl

/-! ## 2. One check for each page -/
variable {m : Mapping} {i k : Nat} {c : Cfg}
private theorem further (start : i % 4096 = 0) (small : k < 4096) (fit : i + k < 2^48) (ac : Access) (ia : 12 ≤ c.iaBits) (oa : 12 ≤ c.oaBits) :
    translate c m.tableByte ac (BitVec.ofNat 64 (i + k)) = shifted k (translate c m.tableByte ac (BitVec.ofNat 64 i)) := by
  have e : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  have h := translate_page c m.tableByte ac (va := BitVec.ofNat 64 i) (k := k) (by omega) ia oa
  rwa [e] at h

theorem canWrite_page (h : m.canWrite i (some c) = true) (start : i % 4096 = 0) (small : k < 4096) (fit : i + k < 2^48) (ia : 12 ≤ c.iaBits)
    (oa : 12 ≤ c.oaBits) : m.canWrite (i + k) (some c) = true := by
  simp only [canWrite] at h ⊢
  rw [further start small fit _ ia oa, okResult_shifted, Option.isSome_map]
  exact h

theorem okByte_page (h : m.okByte i (some c) = true) (start : i % 4096 = 0) (small : k < 4096) (fit : i + k < 2^48) (ia : 12 ≤ c.iaBits)
    (oa : 12 ≤ c.oaBits) : m.okByte (i + k) (some c) = true := by
  simp only [okByte] at h ⊢
  rw [further start small fit _ ia oa, further start small fit _ ia oa, okResult_shifted, okResult_shifted, okGuarded_shifted, Option.isSome_map]
  generalize translate c m.tableByte ⟨false, true, false, true⟩ (BitVec.ofNat 64 i) = rd at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨?_, h.1.1.2⟩, h.1.2⟩, h.2⟩
  have one := h.1.1.1
  generalize okResult rd = q at one ⊢
  rcases q with _ | ⟨pa, u⟩
  · exact absurd (show false = true from one) Bool.false_ne_true
  · simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq] at one ⊢
    obtain ⟨⟨lo, hi, io, src⟩, none_⟩ := one
    have even : pa % 4096 = 0 := by unfold source at src; omega
    have cut_ : m.cut = 4096 * m.tabs.length := rfl
    have stop_ : m.stop = m.cut + 4096 * m.pages.length := rfl
    refine ⟨⟨by omega, by omega, ?_, ?_⟩, none_⟩
    · have same : (pa + k) >>> 16 = pa >>> 16 := by rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
      unfold isMMIO at io ⊢
      rw [same]; exact io
    · unfold source at src ⊢
      rw [show (pa + k - m.cut) / 4096 = (pa - m.cut) / 4096 by omega]
      omega

/-- `outputOK` with one walk for each page. `base` is the first byte of a page. -/
def outputPagesOK (m : Mapping) (base size : Nat) : Bool :=
  m.inverseOK && m.checked && decide (base + size ≤ 2^48 ∧ base % 4096 = 0) &&
    match cfgAt SynCore.base 0#64 with
    | none => false
    | some c => decide (12 ≤ c.iaBits ∧ 12 ≤ c.oaBits) &&
        (List.range ((size + 4095) / 4096)).all fun p => m.okByte (base + 4096 * p) (some c) && m.canWrite (base + 4096 * p) (some c)
theorem output_of_pages {base size : Nat} (h : m.outputPagesOK base size = true) : m.outputOK base size = true := by
  unfold outputPagesOK at h
  unfold outputOK rangeOK
  cases e : cfgAt SynCore.base 0#64 with
  | none => rw [e] at h; simp at h
  | some c =>
    rw [e] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h ⊢
    obtain ⟨⟨⟨inv, chk⟩, fit, start⟩, ⟨ia, oa⟩, all⟩ := h
    have split_ : ∀ j < size, base + j = base + 4096 * (j / 4096) + j % 4096 := fun j _ => by omega
    refine ⟨⟨inv, ⟨chk, fit⟩, fun j hj => ?_⟩, fun j hj => ?_⟩
    · rw [split_ j hj]
      exact okByte_page (all _ (by omega)).1 (by omega) (Nat.mod_lt _ (by decide)) (by omega) ia oa
    · rw [split_ j hj]
      exact canWrite_page (all _ (by omega)).2 (by omega) (Nat.mod_lt _ (by decide)) (by omega) ia oa
end Mapping
end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
