/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Frame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.ByteMap
/-!
# `Release.TwoRun.CalleeSummary.Push.HeapMirror`: push's writes as byte-map stores (D2309 C1)

The trace's view writes (`Ent.wr`) are `writeLE` stores on a mirrored byte map (`wr_writeLE`,
no wrap). `Ent.mAt m`: the byte map `m` after push's four stores (the frame record, the saved
`X19`, the pushed byte, the new size), in program order. `viewAt19_mAt`: at the return, the
view is `mAt m` wherever the entry view mirrors `m` outside `foot`.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
set_option autoImplicit false

/-- **A view write is a byte-map store** where the old view mirrors the old map. -/
theorem wr_writeLE {W : BitVec 64 → Option (BitVec 8)} {m : ByteMap} {va : BitVec 64} {n : Nat}
    {f : Nat → BitVec 8} {v : BitVec (n * 8)} (hn : va.toNat + n ≤ 2 ^ 64)
    (hf : ∀ j < n, f j = v.extractLsb' (8 * j) 8) {x : BitVec 64}
    (hW : ¬ (x - va).toNat < n → W x = some (m x)) :
    Ent.wr W va n f x = some (writeLE m va n v x) := by
  have hs : (x - va).toNat = (2 ^ 64 - va.toNat + x.toNat) % 2 ^ 64 := BitVec.toNat_sub x va
  have hx := x.isLt
  have hv := va.isLt
  unfold Ent.wr writeLE
  by_cases h : (x - va).toNat < n
  · have hin : va.toNat ≤ x.toNat ∧ x.toNat < va.toNat + n := by omega
    have hd : (x - va).toNat = x.toNat - va.toNat := by omega
    rw [if_pos h, if_pos hin, hf _ h, hd]
  · have hout : ¬ (va.toNat ≤ x.toNat ∧ x.toNat < va.toNat + n) := by omega
    rw [if_neg h, if_neg hout, hW h]

namespace Ent
variable (e : Ent)

/-- The byte map `m` after push's four stores, in program order. -/
def mAt (m : ByteMap) : ByteMap :=
  writeLE (writeLE (writeLE (writeLE m (e.sp - 32#64) 16
    ((e.g0[30] ++ e.g0[29]).cast (by decide)))
    (e.sp - 16#64) 8 e.g0[19]) (e.a + e.n + 24#64) 1 (e.g0[1].extractLsb' 0 8))
    (e.a + 8#64) 8 (e.n + 1#64)

theorem viewAt19_eq : e.viewAt 19 =
    wr (wr (wr (wr e.V (e.sp - 32#64) 16 (le (e.g0[30] ++ e.g0[29])))
      (e.sp - 16#64) 8 (le e.g0[19])) (e.a + e.n + 24#64) 1 (le e.g0[1]))
      (e.a + 8#64) 8 (le (e.n + 1#64)) := rfl

/-- **At the return the view is `mAt m`** wherever the entry view mirrors `m` outside `foot`. -/
theorem viewAt19_mAt (h : e.Ok) {m : ByteMap} {x : BitVec 64}
    (hm : ¬ e.foot x → e.V x = some (m x)) : e.viewAt 19 x = some (e.mAt m x) := by
  obtain ⟨-, room, -, ⟨sp1, sp2⟩, -, aL, -, -, -, -, -, -⟩ := h
  have hsp32 : (e.sp - 32#64).toNat = e.sp.toNat - 32 := by
    rw [BitVec.toNat_sub]; simp; omega
  have hsp16 : (e.sp - 16#64).toNat = e.sp.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp; omega
  have ha8 : (e.a + 8#64).toNat = e.a.toNat + 8 := by
    rw [BitVec.toNat_add]; simp; omega
  have hn : e.n.toNat < 2 ^ 64 := e.n.isLt
  have han : (e.a + e.n + 24#64).toNat = e.a.toNat + e.n.toNat + 24 := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
  have nf : ∀ {va : BitVec 64} {k : Nat}, k ≤ 2 ^ 64 → ¬ (x - va).toNat < k →
      ¬ KitMem.InFootX va k x := fun hk h hf => h ((lt_iff_inFoot hk).2 hf)
  rw [viewAt19_eq, mAt]
  refine wr_writeLE (by omega) (fun j _ => rfl) (fun h4 => ?_)
  refine wr_writeLE (by omega) (fun j hj => by
    obtain rfl : j = 0 := by omega
    apply BitVec.eq_of_toNat_eq
    simp [le, BitVec.extractLsb'_toNat]) (fun h3 => ?_)
  refine wr_writeLE (by omega) (fun j _ => rfl) (fun h2 => ?_)
  refine wr_writeLE (by omega) (fun j _ => rfl) (fun h1 => ?_)
  exact hm (fun hf => by
    rcases hf with hf | hf | hf | hf
    · exact nf (by decide) h1 hf
    · exact nf (by decide) h2 hf
    · exact nf (by decide) h3 hf
    · exact nf (by decide) h4 hf)

end Ent
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
