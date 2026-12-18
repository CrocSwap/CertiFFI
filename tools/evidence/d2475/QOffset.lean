module
public import QWalk
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Release.Export.LtbSealIrqWitness IsaWitness.Release.Export.LtbSealWitness
open IsaWitness.Release.L6.L3A IsaWitness.ModelIface.Arch.L3A.Chain
namespace TagTest
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- The seal witness has W11's single-page layout. The upper range is disabled. -/
theorem offsetBound {x : BitVec 64} {pa : Nat} (hp : el0ReadPA? stQ x = some pa) :
    pa = 0x20000 + x.toNat % 2^56 ∧ pa < 0x21000 := by
  rw [el0ReadPA_stQ] at hp
  unfold el0ReadPA? at hp
  obtain ⟨c, hc, hr⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨⟨p, u⟩, hok, eq⟩ := Option.bind_eq_some_iff.mp hr
  change some p = some pa at eq
  cases eq
  obtain ⟨a, ng, gp, one⟩ := IsaWitness.Cycle.Proof.L6.L3A.okResult_some hok
  have hm : (⟨.ok pa a ng gp, u⟩ : Alt) ∈ (translate c (memOf stS) readAccess x).alts := by
    unfold readAccess
    rw [one]
    exact List.mem_singleton_self _
  have L := layout x c hc
  obtain ⟨hlo, hpa⟩ := W11.chain_low L hm rfl
  obtain ⟨_, _, _, _, _, good, _⟩ := ok_alt_src hm rfl
  have low : upperHalf x = false := by
    cases h : upperHalf x with
    | false => rfl
    | true =>
      have off : (cfgAt stS 0xffff000000000000#64).any (fun d => d.e0pd) = true := by
        decide +kernel
      rw [← UserView.cfgAt_sameVARange _ x 0xffff000000000000#64
        (by change upperHalf x = _; rw [h]; decide), hc] at off
      have he : c.e0pd = true := off
      simp [he] at good
  have valid : c.vaOutOfRange readAccess x ≠ true := fun h => good (by simp [h])
  have ht : c.addrTop readAccess = 55 := by
    simp [Cfg.addrTop, stQ_tbi x c ((cfgAt_stQ x).trans hc)]
  simp [Cfg.vaOutOfRange, ht, L.ia48, low, field, Nat.shiftRight_eq_div_pow] at valid
  omega

theorem offset {x : BitVec 64} {pa : Nat} (hp : el0ReadPA? stQ x = some pa) :
    pa = 0x20000 + x.toNat % 2^56 := (offsetBound hp).1
