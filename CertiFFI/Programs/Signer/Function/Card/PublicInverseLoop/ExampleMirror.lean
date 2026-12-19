/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleRelated
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleMemory
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

private def readCheck (cfg : Option Cfg) (i : Nat) : Bool :=
  match cfg with
  | none => false
  | some c =>
    match okResult (translate c byte ⟨false,true,false,true⟩ (BitVec.ofNat 64 i)) with
    | some (pa, u) => pa == i && u.isNone && !isMMIO pa && (i / 4096 ∈ pages)
    | none => false

private def addresses : List Nat :=
  (List.range 288).map (0x10000 + ·) ++ (List.range 80).map (x6Off + ·)

private theorem checked :
    addresses.all (readCheck (cfgAt initial 0#64)) = true := by decide +kernel

private theorem extent {x : BitVec 64} (h : Push.bytesOf' heap x) :
    x.toNat < 2^55 ∧ x.toNat ∈ addresses := by
  have span : (65536 ≤ x.toNat ∧ x.toNat < 65824) ∨
      (x6Off ≤ x.toNat ∧ x.toNat < x6Off + 80) := by
    rcases h with ⟨c,hc,h⟩ | ⟨p,hp,h⟩ | ⟨r,hr,h⟩
    · simp only [heap, objects, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        simp [InRegion, objectAt, ctor, x6Off, x5Off] at h ⊢ <;> omega
    · simp only [heap, List.mem_singleton] at hp
      subst p
      rcases h with h | ⟨b,hb,h⟩
      · simp [page, InRegion] at h; omega
      · rcases in_blocks hb with rfl | rfl | rfl <;> simp [InRegion, page] at h <;> omega
    · simp only [heap, List.mem_singleton] at hr
      subst r
      simp [page, Page.metadata, InRegion] at h
      omega
  constructor
  · unfold x6Off at span; omega
  simp only [addresses, List.mem_append, List.mem_map, List.mem_range]
  rcases span with h | h
  · exact .inl ⟨x.toNat - 65536, by omega, by omega⟩
  · exact .inr ⟨x.toNat - x6Off, by omega, by omega⟩

theorem heap_at : HeapAt heap reading initial := by
  refine ⟨fun _ h => (extent h).1, ?_, related⟩
  intro x hx
  obtain ⟨low, inside⟩ := extent hx
  have check := List.all_eq_true.mp checked x.toNat inside
  have hc : cfgAt initial x = cfgAt initial 0#64 := by
    apply CertiFFI.Card.Rules.Release.Export.SvebViewKeep.cfgAt_sameHalf
    change x.toNat.testBit 55 = false
    exact Nat.testBit_lt_two_pow low
  rw [← hc] at check
  unfold el0ReadByte?
  rw [mem]
  cases he : cfgAt initial x with
  | none => simp [he, readCheck] at check
  | some c =>
    simp only [readCheck, he] at check
    rw [show BitVec.ofNat 64 x.toNat = x from by simp] at check
    cases ho : okResult (translate c byte ⟨false,true,false,true⟩ x) with
    | none => simp [ho] at check
    | some q =>
      rcases q with ⟨pa,u⟩
      rw [ho] at check
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
        Option.isNone_iff_eq_none, decide_eq_true_eq] at check
      obtain ⟨⟨⟨rfl,rfl⟩,hm⟩,hp⟩ := check
      have hl := lookup x.toNat
      rw [ite_eq_left ((in_ram _).mpr (.inr hp))] at hl
      simpa [ho, need, hm, applyUpdate, reading] using hl

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
