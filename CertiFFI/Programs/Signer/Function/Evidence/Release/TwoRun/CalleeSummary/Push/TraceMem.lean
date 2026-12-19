/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Trace
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.WriteKeep
/-!
# `Release.TwoRun.CalleeSummary.Push.TraceMem`: the trace invariant's memory side (D2309 C1)

`viewAt_code`: no trace write touches the code (`Ent.Ok`'s separation), so every step's view
reads the entry view's code bytes. `memNext`: across a cycle's two hops (`Step.cycle_hops`),
with the next view on the trajectory, the code image, `ReadDescDisjoint`, the store targets'
no-alias and writability, the load sources' Normal leaves and the configuration carry to the
next cycle start.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.KitMem
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option autoImplicit false

namespace Ent
variable {e : Ent}

/-- A write at `va` of `n` bytes misses `x` when `x`'s range and `[va, va + n)` are disjoint
in the low half. -/
theorem wr_miss {W : BitVec 64 → Option (BitVec 8)} {va x : BitVec 64} {n : Nat}
    {f : Nat → BitVec 8} (hx : x.toNat < 2 ^ 55) (hv : va.toNat + n ≤ 2 ^ 55)
    (h : x.toNat < va.toNat ∨ va.toNat + n ≤ x.toNat) : wr W va n f x = W x := by
  unfold wr
  have : ¬ (x - va).toNat < n := by
    rw [BitVec.toNat_sub]
    omega
  rw [if_neg this]

/-- **No trace write touches the code.** -/
theorem viewAt_code (h : e.Ok) (k i : Nat) (hi : i < codeLen) :
    e.viewAt k (e.pc0 + BitVec.ofNat 64 i) = e.V (e.pc0 + BitVec.ofNat 64 i) := by
  have hcl : codeLen = 124 := rfl
  have e0 := e.pc0_toNat h
  have eb := e.pc0_bound h
  have hx : (e.pc0 + BitVec.ofNat 64 i).toNat = e.pc0.toNat + i := by
    rw [e.pc0_add_toNat h (Nat.le_of_lt hi), e0]
  have hxl : (e.pc0 + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
    rw [hx, e0]; omega
  obtain ⟨-, room, -, ⟨sp1, sp2⟩, -, aL, -, dS, dO, -, -, -, -, -⟩ := h
  have spm32 : (e.sp - 32#64).toNat = e.sp.toNat - 32 := by
    rw [BitVec.toNat_sub]; simp; omega
  have spm16 : (e.sp - 16#64).toNat = e.sp.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp; omega
  have a8 : (e.a + 8#64).toNat = e.a.toNat + 8 := by
    rw [BitVec.toNat_add]; simp; omega
  induction k with
  | zero => rfl
  | succ k ih =>
    show e.stepV k (e.viewAt k) _ = _
    unfold stepV
    split
    · rw [wr_miss hxl (by rw [spm32]; omega) (by rw [hx, spm32]; omega)]; exact ih
    · rw [wr_miss hxl (by rw [spm16]; omega) (by rw [hx, spm16]; omega)]; exact ih
    · have hn : e.n.toNat < 2 ^ 55 := by omega
      have an : (e.a + e.n + 24#64).toNat = e.a.toNat + e.n.toNat + 24 := by
        rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
      rw [wr_miss hxl (by rw [an]; omega) (by rw [hx, an]; omega)]; exact ih
    · rw [wr_miss hxl (by rw [a8]; omega) (by rw [hx, a8]; omega)]; exact ih
    · exact ih

end Ent

/-- A low VA (below `2 ^ 55`) has bit 55 clear. -/
theorem bit55_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 55) : x.getLsbD 55 = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow h

/-- The code addresses are low (at the load base). -/
theorem code_low (e : Ent) (h : e.Ok) (i : Nat) (hi : i < codeLen) :
    (e.pc0 + BitVec.ofNat 64 i).getLsbD 55 = false := by
  apply bit55_of_lt
  have eb := e.pc0_bound h
  rw [e.pc0_add_toNat h (Nat.le_of_lt hi)]
  omega

/-- The code addresses are untagged (D2473). -/
theorem code_untagged (e : Ent) (h : e.Ok) (i : Nat) (hi : i < codeLen) :
    KitMem.Untagged (e.pc0 + BitVec.ofNat 64 i) := by
  unfold KitMem.Untagged
  have eb := e.pc0_bound h
  rw [e.pc0_add_toNat h (Nat.le_of_lt hi)]
  omega

section Mem
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

/-- **The memory side of the trace invariant carries across a cycle's two hops**, given the
next view on the trajectory. -/
theorem Inv.memNext {e : Ent} {s0 s t sX : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s)
    (h1 : Step.Hop (seeReset s) sX) (h2 : Step.Hop sX (seeReset t))
    (hv : ∀ q : BitVec 64, KitMem.Untagged q →
      el0ReadByte? (seeReset t) q = e.viewAt (k + 1) q) :
    Step.CodeImg (seeReset t) e.pc0 codeLen img ∧
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset t) ∧
      (∀ r ∈ e.stores, WriteNoAlias (seeReset t) r.1 r.2) ∧
      (∀ r ∈ e.stores, ∀ i < r.2,
        (el0Write? (seeReset t) (r.1 + BitVec.ofNat 64 i)).isSome) ∧
      (∀ r ∈ e.loads, ∀ i < r.2, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t)
        (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ q, cfgAt (seeReset t) q = cfgAt (seeReset s0) q := by
  refine ⟨Step.CodeImg.keep h1 h2 (fun i hi => ?_) hI.code, h2.rdd (h1.rdd hI.rdd),
    fun r hr => h2.wna (h1.wna (hI.wna r hr)),
    fun r hr i hi => Step.Hop.writable h2 (Step.Hop.writable h1 (hI.wr r hr i hi)),
    fun r hr i hi => CertiFFI.Card.Rules.Release.Export.SvebLeafFlags.normalLeaf_of_taken h2.1 h2.2
      (CertiFFI.Card.Rules.Release.Export.SvebLeafFlags.normalLeaf_of_taken h1.1 h1.2 (hI.nl r hr i hi)),
    fun q => (h2.2 q).trans ((h1.2 q).trans (hI.cfg q))⟩
  rw [hv _ (code_untagged e hok i hi), hI.view _ (code_untagged e hok i hi), Ent.viewAt_code hok,
    Ent.viewAt_code hok] <;>
    exact hi

end Mem
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
