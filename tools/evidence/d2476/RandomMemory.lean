module
public import RandomWalk
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Release.Export.IscVarW IsaWitness.Release.L6.L3A
open IsaWitness.ModelIface.Arch.L3A.Chain
open OSWitness.Machine OSWitness.Contract
namespace RandomTest
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- Invert the only writable leaf. The upper range is disabled, and TBI0 removes
the top byte of a low address. -/
private theorem invert {x : VA} {p : Nat} (hp : el0ReadPA? stS x = some p) :
    p = 0x20000 + x.toNat % 2^56 ∧ p < 0x21000 := by
  unfold el0ReadPA? at hp
  obtain ⟨c, hc, hr⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨⟨q, up⟩, ho, eq⟩ := Option.bind_eq_some_iff.mp hr
  change some q = some p at eq
  cases eq
  obtain ⟨a, ng, gp, one⟩ := IsaWitness.Cycle.Proof.L6.L3A.okResult_some ho
  have hm : (⟨.ok p a ng gp, up⟩ : Alt) ∈ (translate c (memOf stS) readAccess x).alts := by
    unfold readAccess
    rw [one]
    exact List.mem_singleton_self _
  have L := layout x c hc
  obtain ⟨hlo, hpa⟩ := W11.chain_low L hm rfl
  obtain ⟨_, _, _, _, _, good, _⟩ := ok_alt_src hm rfl
  cases h : upperHalf x with
  | true =>
    have off : (cfgAt stS 0xffff000000000000#64).any (fun d => d.e0pd) = true := by
      decide +kernel
    rw [← UserView.cfgAt_sameVARange _ x 0xffff000000000000#64
      (by change upperHalf x = _; rw [h]; decide), hc] at off
    have he : c.e0pd = true := off
    simp [he] at good
  | false =>
    have tag := atBuf.2.2
    rw [← UserView.cfgAt_sameVARange _ x buf
      (by change upperHalf x = _; rw [h]; decide), hc] at tag
    have ht : c.tbi = true := tag
    have valid : c.vaOutOfRange readAccess x ≠ true := fun hv => good (by simp [hv])
    have top : c.addrTop readAccess = 55 := by simp [Cfg.addrTop, ht]
    simp [Cfg.vaOutOfRange, top, L.ia48, h, field, Nat.shiftRight_eq_div_pow] at valid
    omega

private theorem failed (s : State) (x : VA) (h : el0ReadPA? s x = none) :
    el0ReadByte? s x = none := by
  unfold el0ReadPA? at h
  unfold el0ReadByte?
  cases hc : cfgAt s x with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c =>
    rw [hc] at h
    cases he : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with
    | none => simp only [Option.bind_eq_bind, Option.bind_some, he, Option.bind_none]
    | some p => simp [he] at h

private theorem reads {x : VA} {p : Nat} (hp : el0ReadPA? stS x = some p) :
    u.mem x = before.mem.get? p ∧ v.mem x = after.mem.get? p := by
  obtain ⟨he, bound⟩ := invert hp
  have ram := (backed p (.inr (by omega))).2
  refine ⟨?_, IsaWitness.Release.L6.L4B.el0ReadByte_of_pa disAfter ((paAfter x).trans hp) ram⟩
  change el0ReadByte? before x = _
  rw [rawMem]
  have eq : el0ReadByte? before x = el0ReadByte? stS x := by
    unfold el0ReadByte?
    rw [cfgBefore, memBefore, rawMem]
  exact eq.trans (IsaWitness.Release.L6.L4B.el0ReadByte_of_pa readDescDisjoint hp ram)

theorem changed {x : VA} (hp : el0ReadPA? stS x = some 0x20160) :
    u.mem x = some 0#8 ∧ v.mem x = some 0xa5#8 := by
  have ha := (W11.in_ram 0x20160).mpr (by decide)
  rw [(reads hp).1, (reads hp).2, byteAfter, rawMem, lookup, ite_eq_left ha]
  decide +kernel

theorem confined : MemConfinedT ws u.mem v.mem := by
  intro x hout
  cases hp : el0ReadPA? stS x with
  | none =>
    exact (failed _ _ ((paAfter x).trans hp)).trans (failed _ _ ((paBefore x).trans hp)).symm
  | some p =>
    have hn : 0x20160 ≠ p := by
      intro he
      have := (invert hp).1
      apply hout
      refine ⟨buf, ⟨⟨buf,1⟩, List.mem_singleton_self _, 0, by decide, by decide⟩, ?_⟩
      change 352 = x.toNat % 2^56
      omega
    rw [(reads hp).1, (reads hp).2, byteAfter, ite_eq_right hn]
