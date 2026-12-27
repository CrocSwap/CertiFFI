/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformTree
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.TreeInverse
import CertiFFI.Card.Rules.Release.Export.SveV1Closed

/-! Invert the sparse low-half translation using a checked virtual prefix
at every populated descriptor. A different tagged pointer to a byte is
allowed only if removing the tag gives the same address. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked.Mapping
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Arch.L3A.Tree
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

def label (m : Mapping) (frame : Nat) := (m.prefixes[frame / 4096]?).getD 0

def edgeOK (m : Mapping) (c : Cfg) (p : Nat × Nat) (a : Nat) : Bool :=
  let desc := (readDesc m.tableByte c.ee a).toNat
  !(decide (p.2 ≤ a ∧ a < p.2 + 4096)) || !desc.testBit 0 ||
    decide (m.label (if p.1 < 3 then c.nextTable desc else c.leafBase 3 desc) =
      m.label p.2 * 512 + (a - p.2) / 8)

def inverseOK (m : Mapping) : Bool :=
  m.checked && (cfgAt SynCore.base 0#64).any fun c =>
    decide (m.label c.tableBase0 = 0) && m.tabs.all fun p => m.keys.all (m.edgeOK c p)

variable {m : Mapping} [d : SynCore.Input]

theorem noAlias (h : m.inverseOK = true) (entry v : BitVec 64) (n : Nat)
    (low : v.toNat + n ≤ 2^55) : IsaWitness.Release.Export.KitMem.WriteNoAlias (state m entry) v n := by
  unfold inverseOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hm,inv⟩ := h
  have ok := hm
  simp only [checked, Bool.and_eq_true] at ok
  have tree := ok.1.2
  cases hc : cfgAt SynCore.base 0#64 with
  | none => rw [hc] at tree; cases tree
  | some c =>
    rw [hc] at tree inv
    have L := tableLayout (c := c) hm tree
    change (decide (m.label c.tableBase0 = 0) &&
      m.tabs.all fun p => m.keys.all (m.edgeOK c p)) = true at inv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at inv
    have step : ∀ p ∈ m.tabs, ∀ a, p.2 ≤ a → a < p.2 + 4096 → a % 8 = 0 →
        (readDesc m.tableByte c.ee a).toNat.testBit 0 = true →
        m.label (if p.1 < 3 then c.nextTable (readDesc m.tableByte c.ee a).toNat else
          c.leafBase 3 (readDesc m.tableByte c.ee a).toNat) =
            m.label p.2 * 512 + (a - p.2) / 8 := by
      intro p hp a lo hi al hv
      by_cases ha : a ∈ m.keys
      · simpa only [edgeOK, hv, lo, hi, and_self, decide_true, Bool.not_true,
          Bool.false_or, decide_eq_true_eq] using inv.2 p hp a ha
      · rw [emptyDesc al ha] at hv; cases hv
    have lower : ∀ j < n, (v + BitVec.ofNat 64 j).getLsbD 55 = false := by
      intro j hj
      apply Nat.testBit_lt_two_pow
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have same : ∀ x : BitVec 64, x.getLsbD 55 = false → cfgAt (state m entry) x = some c := by
      intro x hx
      rw [SvebViewKeep.cfgAt_sameHalf (state m entry) x 0#64 hx, cfg, hc]
    cases tag : c.tbi with
    | false =>
      refine TreeInverse.noAlias m.label _ (layout hm) (apart hm) ?_ v n lower
      intro x pa c' alt attrs ng gp hx hx' ha good
      rw [same x hx] at hx'
      cases hx'
      rw [walk hm (same x hx)] at ha
      exact TreeInverse.decode L m.label step inv.1 tag hx ha good
    | true =>
      refine TreeInverse.noAliasTagged m.label _ (layout hm) (apart hm) ?_ v n lower
      intro x pa c' alt attrs ng gp hx hx' ha good
      rw [same x hx] at hx'
      cases hx'
      rw [walk hm (same x hx)] at ha
      exact TreeInverse.decodeTagged L m.label step inv.1 tag hx ha good

end CertiFFI.Card.Entry.CallSafety.Platform.Linked.Mapping
end
