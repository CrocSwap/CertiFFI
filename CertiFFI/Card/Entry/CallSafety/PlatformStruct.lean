/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StructClaim
public import CertiFFI.Card.Entry.CallSafety.Versions
public import CertiFFI.Card.Entry.CallSafety.PlatformEntry

/-! Compute the contents of a struct from the same bytes used by the entry state.
One checked range supplies the read grant for the whole struct, padding included. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-! ### One table walk for each page

`rangeOK` walks the tables for every byte. A walk uses the low twelve bits of the address only as the offset in the
page, so that one checked byte gives the whole page. -/
namespace Mapping
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.Std.Cycle IsaWitness.Std.UserView ArmFull

/-- The first byte of every page from `base` on passes, and the configuration has pages of at least 4096 bytes. -/
def pagesOK (m : Mapping) (base pages : Nat) : Bool :=
  m.checked && decide (base % 4096 = 0 ∧ base + 4096 * pages ≤ 2^48) &&
    (cfgAt SynCore.base 0#64).any (fun c => decide (12 ≤ c.iaBits ∧ 12 ≤ c.oaBits)) &&
    (List.range pages).all fun k => m.okByte (base + 4096 * k) (cfgAt SynCore.base 0#64)

private theorem highBits {P j k : Nat} (al : P % 4096 = 0) (hj : j < 4096) (hk : 12 ≤ k) :
    (P + j) >>> k = P >>> k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.shiftRight_add, Nat.shiftRight_add]
  have e : (P + j) >>> 12 = P >>> 12 := by
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  rw [e]

private theorem lowBits {P j k : Nat} (al : P % 4096 = 0) (hj : j < 4096) (hk : 12 ≤ k) :
    (P + j) % 2^k = P % 2^k + j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add, Nat.mod_mul, Nat.mod_mul]
  have e : (P + j) / 2^12 = P / 2^12 := by omega
  rw [e]
  omega

private theorem fieldSame {P j : Nat} (al : P % 4096 = 0) (hj : j < 4096) (hi : Nat) {lo : Nat}
    (hlo : 12 ≤ lo) : field (P + j) hi lo = field P hi lo := by
  unfold field
  rw [highBits al hj hlo]

private theorem granule (g : TGx) : 12 ≤ granuleBits g := by cases g <;> decide

private theorem addrShift (c : Cfg) (level base d : Nat) {v w : BitVec 64} {j : Nat}
    (al : v.toNat % 4096 = 0) (hj : j < 4096) (e : w.toNat = v.toNat + j) :
    c.outputAddr level base d w = c.outputAddr level base d v + j ∧
      c.outputAddr level base d v % 4096 = 0 := by
  unfold Cfg.outputAddr
  dsimp only
  generalize hm : granuleBits c.tgx + stride c.tgx * (3 - level) +
    (if c.contiguous level d = true then contiguousLog c.tgx level else 0) = msb
  have big : 12 ≤ msb := by
    have := granule c.tgx
    omega
  have low := lowBits (P := v.toNat) al hj big
  have lt := Nat.mod_lt (v.toNat + j) (Nat.two_pow_pos msb)
  rw [low] at lt
  rw [e, low, ← Nat.shiftLeft_add_eq_or_of_lt lt, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  refine ⟨by omega, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le big
  have zero : v.toNat % 2^(12 + n) % 4096 = 0 := by
    rw [Nat.pow_add, Nat.mod_mul]
    omega
  have front : ((base >>> (12 + n)) <<< (12 + n)) % 4096 = 0 := by
    rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_left_comm]
    exact Nat.mul_mod_right _ _
  omega

private theorem walkSame (c : Cfg) (M : PhysMem) {v w : BitVec 64} {j : Nat} (oa : 12 ≤ c.oaBits)
    (al : v.toNat % 4096 = 0) (hj : j < 4096) (e : w.toNat = v.toNat + j) :
    ∀ (fuel level base : Nat) (t : TablePerms),
      c.walkFrom M w fuel level base t = c.walkFrom M v fuel level base t
  | 0, _, _, _ => rfl
  | fuel + 1, level, base, t => by
    have slot : c.descAddr level base w = c.descAddr level base v := by
      unfold Cfg.descAddr
      dsimp only
      rw [e, fieldSame al hj _ (Nat.le_trans (granule c.tgx) (Nat.le_add_left _ _))]
    have range (b d : Nat) : c.oaOutOfRange (c.outputAddr level b d w) =
        c.oaOutOfRange (c.outputAddr level b d v) := by
      obtain ⟨shift, zero⟩ := addrShift c level b d al hj e
      unfold Cfg.oaOutOfRange
      rw [shift, highBits zero hj oa]
    unfold Cfg.walkFrom
    dsimp only
    simp only [slot, range, walkSame c M oa al hj e fuel]

private def shiftAlt (j : Nat) (a : Alt) : Alt :=
  match a with
  | ⟨.ok pa attrs nG gp, u⟩ => ⟨.ok (pa + j) attrs nG gp, u⟩
  | a => a

private theorem translateShift (c : Cfg) (M : PhysMem) (acc : Translate.Access) {v w : BitVec 64} {j : Nat}
    (ia : 12 ≤ c.iaBits) (oa : 12 ≤ c.oaBits)
    (al : v.toNat % 4096 = 0) (hj : j < 4096) (e : w.toNat = v.toNat + j) :
    (translate c M acc w).leaf = (translate c M acc v).leaf ∧
      (translate c M acc w).alts = (translate c M acc v).alts.map (shiftAlt j) := by
  have half : upperHalf w = upperHalf v := by
    change w.toNat.testBit 55 = v.toNat.testBit 55
    unfold Nat.testBit
    rw [e, highBits al hj (by decide)]
  have outside : c.vaOutOfRange acc w = c.vaOutOfRange acc v := by
    unfold Cfg.vaOutOfRange
    dsimp only
    rw [half, e, fieldSame al hj _ ia]
  unfold translate
  rw [outside, walkSame c M oa al hj e]
  split
  · exact ⟨rfl, rfl⟩
  · generalize c.walkFrom M v 4 c.startLevel c.tableBase0 {} = r
    obtain ⟨reads, _ | ⟨level, a, d, t⟩⟩ := r
    · exact ⟨rfl, rfl⟩
    · dsimp only
      rw [(addrShift c level (c.leafBase level d.toNat) d.toNat al hj e).1]
      refine ⟨rfl, ?_⟩
      generalize (!acc.fetch && (c.attrs acc d.toNat).device && !acc.aligned) = b1
      generalize (acc.fetch && (c.attrs acc d.toNat).device && (c.el0Perms t d.toNat).x) = b2
      generalize (if acc.fetch = true then !(c.el0Perms t d.toNat).x
        else acc.read && !(c.el0Perms t d.toNat).r || acc.write && !(c.el0Perms t d.toNat).w) = b3
      generalize (c.ha && !d.toNat.testBit 10) = b4
      generalize (c.dbmWritable d.toNat && acc.write) = b5
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

private theorem resultShift {r q : Result} {j : Nat} (e : r.alts = q.alts.map (shiftAlt j)) :
    okResult r = (okResult q).map (fun x => (x.1 + j, x.2)) ∧ okGuarded r = okGuarded q := by
  unfold okResult okGuarded
  rw [e]
  rcases q.alts with _ | ⟨⟨_ | _, _⟩, _ | ⟨⟨_ | _, _⟩, _⟩⟩ <;> exact ⟨rfl, rfl⟩

/-- A byte in the page of a checked first byte passes too. -/
private theorem okSame {m : Mapping} {c : Cfg} {P j : Nat} (ia : 12 ≤ c.iaBits) (oa : 12 ≤ c.oaBits)
    (al : P % 4096 = 0) (hj : j < 4096) (fit : P + j < 2^64) (ok : m.okByte P (some c) = true) :
    m.okByte (P + j) (some c) = true := by
  have v : (BitVec.ofNat 64 P).toNat = P := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have w : (BitVec.ofNat 64 (P + j)).toNat = (BitVec.ofNat 64 P).toNat + j := by
    rw [v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have al' : (BitVec.ofNat 64 P).toNat % 4096 = 0 := by rw [v]; exact al
  obtain ⟨leaf, rd⟩ := translateShift c m.tableByte ⟨false, true, false, true⟩ ia oa al' hj w
  obtain ⟨_, fe⟩ := translateShift c m.tableByte ⟨true, false, false, true⟩ ia oa al' hj w
  simp only [okByte, leaf, (resultShift rd).1, (resultShift fe).1, (resultShift fe).2,
    Bool.and_eq_true, Option.isSome_map] at ok ⊢
  refine ⟨⟨⟨?_, ok.1.1.2⟩, ok.1.2⟩, ok.2⟩
  have hr := ok.1.1.1
  revert hr
  rcases okResult (translate c m.tableByte ⟨false, true, false, true⟩ (BitVec.ofNat 64 P)) with _ | ⟨pa, u⟩
  · intro hr
    cases hr
  · intro hr
    simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨lo, hi, noIO, src⟩, none⟩ := hr
    have zero : pa % 4096 = 0 := by
      unfold source at src
      omega
    refine ⟨⟨by omega, ?_, ?_, ?_⟩, none⟩
    · unfold stop cut at hi ⊢
      omega
    · unfold isMMIO at noIO ⊢
      rw [highBits zero hj (by decide)]
      exact noIO
    · unfold source at src ⊢
      have frame : (pa + j - m.cut) / 4096 = (pa - m.cut) / 4096 := by
        unfold cut at lo ⊢
        omega
      rw [frame]
      omega

/-- Any range inside checked pages is checked. -/
theorem rangeOfPages {m : Mapping} {base pages : Nat} (ok : m.pagesOK base pages = true) (off n : Nat)
    (fit : off + n ≤ 4096 * pages) : m.rangeOK (base + off) n = true := by
  simp only [pagesOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok
  obtain ⟨⟨⟨tables, al, low⟩, wide⟩, first⟩ := ok
  simp only [rangeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨tables, by omega⟩, ?_⟩
  intro j hj
  revert wide first
  rcases cfgAt SynCore.base 0#64 with _ | c
  · intro first wide
    cases wide
  · intro first wide
    simp only [Option.any_some, decide_eq_true_eq] at wide
    have h := okSame wide.1 wide.2 (j := (off + j) % 4096) (by omega) (by omega) (by omega)
      (first ((off + j) / 4096) (by omega))
    rwa [show base + 4096 * ((off + j) / 4096) + (off + j) % 4096 = base + off + j by omega] at h

end Mapping

/-- Element `i` of a field, for a struct at `base`. -/
def structElement (page : Page) (base : Nat) (p : Claim.Part) (i : Nat) : BitVec (p.size * 8) :=
  Versions.pack (fun j => page (base + (p.offset + p.size * i) + j)) p.size

/-- What the page holds in the fields of a struct at `base`. -/
def structContents (page : Page) (base : Nat) : (ps : List Claim.Part) → Claim.Contents ps
  | [] => ()
  | p :: ps => (Vector.ofFn fun i : Fin p.count => structElement page base p i.val,
      structContents page base ps)

/-- The checks on the address and on the places of the fields. -/
def structFits (b : Claim.Block) (base : Nat) : Bool :=
  decide (0 < base) && decide (base % b.align = 0) &&
    b.parts.all fun p => decide (p.offset + p.size * p.count ≤ b.size)

private theorem rangePart {m : Mapping} {base total : Nat} (ok : m.rangeOK base total = true)
    (off size : Nat) (fit : off + size ≤ total) :
    m.rangeOK (base + off) size = true := by
  simp only [Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ok ⊢
  refine ⟨⟨ok.1.1, by omega⟩, ?_⟩
  intro j hj
  rw [Nat.add_assoc]
  exact ok.2 _ (by omega)

/-- Every byte of a checked range is present, readable and in ordinary memory. -/
theorem structRead [d : SynCore.Input] (m : Mapping) (entry : BitVec 64) (base size : Nat)
    (ro : d.writable = false) (ok : m.rangeOK base size = true) :
    Access.ReadGrant (state m entry) (BitVec.ofNat 64 base) size := by
  have r := readElement m entry base size
    (Versions.pack (fun k => d.pageByte (base + k)) size) ro ok
    (fun j => (Versions.pack_byte (fun k => d.pageByte (base + k)) j.isLt).symm)
  refine ⟨⟨r.low, r.normal⟩, ?_⟩
  intro j hj
  have present := congrArg Option.isSome (r.bytes j hj)
  exact present

/-- The fields hold the contents that `structContents` computes. -/
theorem structHolds [d : SynCore.Input] (m : Mapping) (entry : BitVec 64) (base total : Nat)
    (ro : d.writable = false) (ok : m.rangeOK base total = true) :
    (ps : List Claim.Part) → (∀ p ∈ ps, p.offset + p.size * p.count ≤ total) →
      Claim.Holds (Claim.memory (state m entry)) (BitVec.ofNat 64 base) ps
        (structContents d.pageByte base ps)
  | [], _ => trivial
  | p :: ps, fit => by
    refine ⟨?_, structHolds m entry base total ro ok ps
      (fun q hq => fit q (List.mem_cons_of_mem _ hq))⟩
    intro i hi
    have whole := fit p List.mem_cons_self
    have last : p.size * i + p.size ≤ p.size * p.count := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hi
    have view : Versions.wordView (Claim.memory (state m entry))
        (BitVec.ofNat 64 base + BitVec.ofNat 64 (p.offset + p.size * i)) p.size
        (structElement d.pageByte base p i) := by
      rw [← BitVec.ofNat_add]
      exact (readElement m entry (base + (p.offset + p.size * i)) p.size
        (structElement d.pageByte base p i) ro
        (rangePart ok (p.offset + p.size * i) p.size (by omega))
        (fun j => (Versions.pack_byte
          (fun k => d.pageByte (base + (p.offset + p.size * i) + k)) j.isLt).symm)).bytes
    have value : (Vector.ofFn fun k : Fin p.count => structElement d.pageByte base p k.val)[i] =
        structElement d.pageByte base p i := by
      simp only [Vector.getElem_ofFn]
    rw [← value] at view
    exact view

/-- A struct in checked pages meets what the claim asks of the caller. -/
theorem structGiven [d : SynCore.Input] (m : Mapping) (entry : BitVec 64) (b : Claim.Block)
    (base : Nat) (ro : d.writable = false) (ok : m.rangeOK base b.size = true)
    (fits : structFits b base = true)
    (pointer : Claim.arg 64 (state m entry) b.reg = BitVec.ofNat 64 base) :
    Claim.BlockGiven b (state m entry) (structContents d.pageByte base b.parts) := by
  simp only [structFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at fits
  obtain ⟨⟨pos, aligned⟩, inside⟩ := fits
  have bound : base + b.size ≤ 2^48 := by
    simp only [Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.2
  have small : (BitVec.ofNat 64 base).toNat = base := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pointer]
    intro zero
    have e : (BitVec.ofNat 64 base).toNat = 0 := congrArg BitVec.toNat zero
    rw [small] at e
    omega
  · rw [pointer, small]
    exact aligned
  · rw [pointer]
    exact structRead m entry base b.size ro ok
  · rw [pointer]
    exact structHolds m entry base b.size ro ok b.parts inside

end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
