/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.FetchWordCfg
public import CertiFFI.Card.Tests.State.W11.Slots
public import CertiFFI.Card.Tests.State.W11.W11Map
public import IsaWitness.Cycle.Export.UserReadMap

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open IsaWitness.Cycle.Proof.User.Translation (ReadPAInjOn ReadDescDisjoint)

private theorem offsetOfOk {x : BitVec 64} {pa : Nat} {c : Cfg} {a : Alt} {attrs : Attrs}
    {ng gp : Bool} (hc : cfgAt st x = some c)
    (ha : a ∈ (translate c (memOf st) readAccess x).alts) (ok : a.outcome = .ok pa attrs ng gp) :
    pa = 0x20000 + x.toNat % 2^56 := by
  have L := layout x c hc
  obtain ⟨hlo, hpa⟩ := chain_low L ha ok
  obtain ⟨_, _, _, _, _, good, _⟩ := ok_alt_src ha ok
  have low : upperHalf x = false := by
    cases h : upperHalf x with
    | false => rfl
    | true =>
      have off : (cfgAt st 0xffff000000000000#64).any (fun d => d.e0pd) = true := by
        decide +kernel
      rw [← UserView.cfgAt_sameVARange _ x 0xffff000000000000#64
        (by change upperHalf x = _; rw [h]; decide), hc] at off
      have he : c.e0pd = true := off
      simp [he] at good
  have ia := (chainLayout_iff.mp L).2.1
  have valid : c.vaOutOfRange readAccess x = false := by
    simpa [Bool.or_eq_true] using (show c.vaOutOfRange readAccess x ≠ true from
      fun h => good (by simp [h]))
  have top : c.addrTop readAccess = 55 ∨ c.addrTop readAccess = 63 := by
    unfold Cfg.addrTop
    split <;> first | simp | split <;> simp
  rcases top with ht | ht <;>
    simp [Cfg.vaOutOfRange, ht, ia, low, field, Nat.shiftRight_eq_div_pow] at valid <;> omega

theorem split_offset {x : BitVec 64} {pa : Nat} (hp : el0ReadPA? st x = some pa) :
    pa = 0x20000 + x.toNat % 2^56 := by
  unfold el0ReadPA? at hp
  cases hx : cfgAt st x with
  | none => rw [hx] at hp; cases hp
  | some d =>
    rw [hx] at hp
    change (okResult (translate d (memOf st) readAccess x)).bind
      (fun p => some p.1) = some pa at hp
    unfold okResult at hp
    split at hp
    · rename_i p attrs ng gp upd he
      cases hp
      have hm : (⟨.ok p attrs ng gp, upd⟩ : Alt) ∈ (translate d (memOf st) readAccess x).alts :=
        by rw [he]; exact List.mem_singleton_self _
      exact offsetOfOk hx hm rfl
    · cases hp

theorem split_read_map_sat :
    ∃ s, ReadDescDisjoint s ∧ DataMemoryBacked s ∧ ReadPAInjOn s (fun _ => True) ∧
      el0ReadPA? s 0#64 = some 0x20000 ∧ s = st := by
  refine ⟨st, ?_, dataBacked, ?_, readable_mapping, rfl⟩
  · intro x y c pa hc hp a ha i hi
    change a ∈ (translate c (memOf st) readAccess y).reads at ha
    by_cases h : (c.epd || c.vaOutOfRange readAccess y || c.e0pd) = true
    · rw [translate_noleaf c _ readAccess y h] at ha
      cases ha
    rw [translate_reads c _ readAccess y h] at ha
    have := read_separation x y c pa hp hc a ha
    omega
  · intro x _ y pa hx hy
    exact Nat.add_left_cancel ((split_offset hy).symm.trans (split_offset hx))

end CertiFFI.Card.Tests.State.W11
