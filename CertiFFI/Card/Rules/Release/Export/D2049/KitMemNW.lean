/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitMem
public import CertiFFI.Card.Tests.State.W11.W11ReadMap
/-!
# IsaWitness.Release.Export.D2049.KitMemNW

D2492: a NONEMPTY joint witness for `KitMem.writeNoAlias_of_X`. Its hypothesis `WriteNoAliasX`
holds at a one-byte footprint (`va = 0x10`, `n = 1`) whose byte is EL0-readable
(`el0ReadPA? stX 0x10 = some 0x20010`, `hit`), so every inner guard of A1, A2 and A3 is met.

`stX` is W11's state with `TCR_EL2.TBI0` (bit 37) clear. The exact-footprint A1 is false at
`TBI0 = 1` for any readable footprint, because a tagged twin reads the same PA (W11
`split_offset`: `pa = 0x20000 + x % 2^56`). At `TBI0 = 0` an EL0-readable VA is below `0x1000`
and reads PA `0x20000 + va` (`splitX`). Every walk descriptor lies below `0x4000` (`descBound`),
apart from the data page at `0x20000`.
-/
@[expose] public noncomputable section
open CertiFFI.Card.Tests.State.W11
namespace CertiFFI.Card.Rules.Release.Export.D2049.KitMemNW
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Tests.State.W11 (st byte tbM)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- W11's state with `TCR_EL2.TBI0` (bit 37) clear. -/
def stX : State :=
  { st with
    regs := { st.regs with
      bank_BitVec_64 := st.regs.bank_BitVec_64.set .TCR_EL2
        (st.regs.bank_BitVec_64 .TCR_EL2 &&& ~~~0x2000000000#64) } }

private theorem lookupX (x : Nat) :
    stX.mem.get? x = if x ∈ CertiFFI.Card.Tests.State.W11.ram then some (byte x) else none := by
  unfold stX
  dsimp only
  exact CertiFFI.Card.Tests.State.W11.lookup x

theorem memX : memOf stX = byte := by
  funext x
  change stX.mem.getD x 0 = _
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, lookupX]
  split
  · rfl
  · rename_i h
    rw [CertiFFI.Card.Tests.State.W11.in_ram] at h
    change 0#8 = byte x
    unfold byte CertiFFI.Card.Tests.State.W11.word
    split
    · repeat' first | split | omega | simp
    · rfl

private def chainOk (m : PhysMem) (c : Translate.Cfg) : Bool :=
  (match c.tgx with | .TGx_4KB => true | _ => false) && c.iaBits == 48 && c.tableBase0 == 0 &&
  (readDesc m c.ee 0).toNat.testBit 0 && (readDesc m c.ee 0).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0).toNat == 0x1000 &&
  (readDesc m c.ee 0x1000).toNat.testBit 0 && (readDesc m c.ee 0x1000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x1000).toNat == 0x2000 &&
  (readDesc m c.ee 0x2000).toNat.testBit 0 && (readDesc m c.ee 0x2000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x2000).toNat == 0x3000 &&
  c.leafBase 3 (readDesc m c.ee 0x3000).toNat == 0x20000 && !(readDesc m c.ee
      0x3000).toNat.testBit 52

private theorem readDesc_zero (m : PhysMem) (ee : Bool) (a : Nat)
    (h : ∀ i < 8, m (a + i) = 0#8) : readDesc m ee a = 0#64 := by
  have h0 : m a = 0#8 := by simpa using h 0 (by decide)
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, h 1 (by decide),
    h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide)]
  cases ee <;> rfl

/-- One kernel evaluation per half: the chain layout; the lower half has no top-byte ignore and
EL0 access, the upper half is closed to EL0. -/
private theorem both :
    (cfgAt stX 0#64).any (fun d => chainOk byte d && !d.tbi && !d.e0pd) = true ∧
    (cfgAt stX 0xFFFF000000000000#64).any (fun d => chainOk byte d && d.e0pd) = true := by
  decide +kernel

private theorem anyMono {o : Option Cfg} {p q : Cfg → Bool} (h : o.any p = true)
    (hpq : ∀ d, p d = true → q d = true) : o.any q = true := by
  cases o with
  | none => cases h
  | some d => exact hpq d h

private theorem lowCfg : (cfgAt stX 0#64).any (fun d => !d.tbi && !d.e0pd) = true :=
  anyMono both.1 fun d h => by simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1.2, h.2⟩

private theorem highCfg : (cfgAt stX 0xffff000000000000#64).any (fun d => d.e0pd) = true :=
  anyMono both.2 fun d h => by simp only [Bool.and_eq_true] at h; exact h.2

private theorem half (va : BitVec 64) : (cfgAt stX va).any (chainOk byte) = true := by
  rcases halves stX va with h | h <;> rw [h]
  · exact anyMono both.1 fun d h => by simp only [Bool.and_eq_true] at h; exact h.1.1
  · exact anyMono both.2 fun d h => by simp only [Bool.and_eq_true] at h; exact h.1

private theorem layoutX (va : BitVec 64) (c : Cfg) (hc : cfgAt stX va = some c) :
    ChainLayout c (memOf stX) tbM tbM 0x20000 := by
  have hc := half va
  rw [‹cfgAt stX va = some c›] at hc
  change chainOk byte c = true at hc
  rw [memX]
  simp only [chainOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hc
  obtain ⟨g, ia, b0, t00, t01, n0, t10, t11, n1, t20, t21, n2, lf, nc⟩ := hc
  refine chainLayout_iff.2 ⟨?_, ia, (by rw [b0]; rfl), ?_, ?_, ?_, ?_, ⟨lf, nc⟩, (by decide)⟩
  · revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  · intro l hl; simp only [tbM]; omega
  · intro l hl; simp only [tbM]; omega
  · intro l hl a h1 h2 h3 hne
    have hz : readDesc byte c.ee a = 0#64 := by
      apply readDesc_zero
      intro i hi
      unfold byte
      rw [ite_eq_right (by unfold tbM at *; omega)]
      rfl
    rw [hz]; decide
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨t00, t01, n0⟩
    · exact ⟨t10, t11, n1⟩
    · exact ⟨t20, t21, n2⟩

private theorem offsetOfOk {x : BitVec 64} {pa : Nat} {c : Cfg} {a : Alt} {attrs : Attrs}
    {ng gp : Bool} (hc : cfgAt stX x = some c)
    (ha : a ∈ (translate c (memOf stX) readAccess x).alts) (ok : a.outcome = .ok pa attrs ng gp) :
    x.toNat < 4096 ∧ pa = 0x20000 + x.toNat := by
  have L := layoutX x c hc
  obtain ⟨hlo, hpa⟩ := CertiFFI.Card.Tests.State.W11.chain_low L ha ok
  obtain ⟨_, _, _, _, _, good, _⟩ := ok_alt_src ha ok
  have low : upperHalf x = false := by
    cases h : upperHalf x with
    | false => rfl
    | true =>
      have off := highCfg
      rw [← UserView.cfgAt_sameVARange _ x 0xffff000000000000#64
        (by change upperHalf x = _; rw [h]; decide), hc] at off
      have he : c.e0pd = true := off
      simp [he] at good
  have lc := lowCfg
  rw [← UserView.cfgAt_sameVARange _ x 0#64
    (by change upperHalf x = _; rw [low]; decide), hc] at lc
  have ht : c.tbi = false := by
    have : (!c.tbi && !c.e0pd) = true := lc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1
  have ia := (chainLayout_iff.mp L).2.1
  have valid : c.vaOutOfRange readAccess x = false := by
    simpa [Bool.or_eq_true] using (show c.vaOutOfRange readAccess x ≠ true from
      fun h => good (by simp [h]))
  have top : c.addrTop readAccess = 63 := by
    simp [Cfg.addrTop, ht]
  simp [Cfg.vaOutOfRange, top, ia, low, field, Nat.shiftRight_eq_div_pow] at valid
  have hx := x.isLt
  constructor <;> omega

/-- At `stX` an EL0-readable VA is below `0x1000` and reads PA `0x20000 + va`. -/
private theorem splitX {x : BitVec 64} {pa : Nat} (hp : el0ReadPA? stX x = some pa) :
    x.toNat < 4096 ∧ pa = 0x20000 + x.toNat := by
  unfold el0ReadPA? at hp
  cases hx : cfgAt stX x with
  | none => rw [hx] at hp; cases hp
  | some d =>
    rw [hx] at hp
    change (okResult (translate d (memOf stX) readAccess x)).bind
      (fun p => some p.1) = some pa at hp
    unfold okResult at hp
    split at hp
    · rename_i p attrs ng gp upd he
      cases hp
      have hm : (⟨.ok p attrs ng gp, upd⟩ : Alt) ∈ (translate d (memOf stX) readAccess x).alts :=
        by rw [he]; exact List.mem_singleton_self _
      exact offsetOfOk hx hm rfl
    · cases hp

/-- Every descriptor any walk from `stX` reads lies below the data page. -/
private theorem descBound {y : BitVec 64} {c : Cfg} {acc : Access} (hc : cfgAt stX y = some c)
    {d : Nat} (hd : d ∈ (translate c (memOf stX) acc y).reads) : d + 8 ≤ 0x20000 := by
  by_cases h : (c.epd || c.vaOutOfRange acc y || c.e0pd) = true
  · rw [translate_noleaf c _ acc y h] at hd; cases hd
  rw [translate_reads c _ acc y h] at hd
  obtain ⟨l, hl, _, bound, _⟩ := (walk_good (layoutX y c hc) y).1 d hd
  unfold tbM at bound
  omega

/-- The footprint byte is EL0-readable: the inner guards are met. -/
theorem hit : el0ReadPA? stX 0x10#64 = some 0x20010 := by
  unfold el0ReadPA?
  rw [memX]
  decide +kernel

/-- **Nonempty witness of `writeNoAlias_of_X`**: `WriteNoAliasX` at a one-byte EL0-readable
footprint (`hit`). -/
theorem w_writeNoAlias_of_X_nonempty :
    ∃ (s : State) (va : BitVec 64) (n : Nat), WriteNoAliasX s va n :=
  ⟨stX, 0x10#64, 1,
    fun x _ j hj pa h1 h2 => by
      obtain ⟨-, e1⟩ := splitX h1
      obtain ⟨-, e2⟩ := splitX h2
      refine ⟨j, hj, BitVec.eq_of_toNat_eq ?_⟩
      rw [e1] at e2
      omega,
    fun j _ pa h1 y c acc hc d hd ⟨_, hlt⟩ => by
      have := (splitX h1).2
      have := descBound hc hd
      have : pa ≥ 0x20000 := by omega
      omega,
    fun x pa _ h j _ c acc hc d hd i hi heq => by
      have := (splitX h).2
      have := descBound hc hd
      omega⟩

end CertiFFI.Card.Rules.Release.Export.D2049.KitMemNW
