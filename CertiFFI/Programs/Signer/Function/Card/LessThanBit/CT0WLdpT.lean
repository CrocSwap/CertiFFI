/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Base.Tools.Export.InstructionFacts.STwoRun
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpTLabels
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpTPublic
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpTRule
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpTFields
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard

/-! # `LessThanBit.CT0WLdpT`: the card's four `LDP` words (D2122 LDP template)

Words 0, 1, 12 and 15 of `lessThanBit` are 64-bit signed-offset `LDP` loads of limb pairs:
`ldp x8, x11, [x1, #8]`, `ldp x9, x10, [x0, #8]`, `ldp x13, x14, [x0, #24]` and
`ldp x12, x9, [x1, #24]` (VAs `pb + 8`, `pa + 8`, `pa + 24`, `pb + 24`).

Card-level assembly only (no model reasoning), over the card interface
`Release.Export.CT0LdpCard` (G2 (B): real declarations). `o9bL_ldp` instantiates
`CT0LdpCard.ldpWord_card` (E2 with `SPESampleSubclass` secret) at the word's start label
`ltbSL k x`, whose `I` part is `ltbIX k` (the ALU words' `I`) plus `LdpX x` = `LdpReadFacts`, the
per-state facts the paired read needs. The closure facts `LdpCoreInv` of `ltbIX k` and its two `X`
frames are premises here; `CT0WLdpClose` supplies them. `o9bL_0`, `o9bL_1`, `o9bL_12`, `o9bL_15`
are the four instances.
-/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
set_option autoImplicit false

/-! ## The word table -/

theorem words_0 : LdpEnc (words 0) x0w := by decide
theorem words_1 : LdpEnc (words 1) x1w := by decide
theorem words_12 : LdpEnc (words 12) x12w := by decide
theorem words_15 : LdpEnc (words 15) x15w := by decide

/-! ## Labels -/

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)

/-! ## Public-set inclusion for two written registers -/

theorem cyc_mem (k : Nat) {l : Loc} (hl : l ∈ IsaWitness.Release.TwoRun.cyclePubP)
    (hn : ∀ i, l ≠ .gpr i) : l ∈ ltbPub k :=
  List.mem_filter.mpr ⟨List.mem_append_left _ hl, ltbKeep_of_ne hn⟩

theorem igp_mem (k : Nat) : Loc.bBool .InGuardedPage ∈ ltbPub k :=
  List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_singleton_self _), by simp [ltbKeep]⟩

open IsaWitness.Std in
/-- `HSub2` when both written registers are secret at the next step. -/
theorem hsub2_of (k : Nat) (r1 r2 : BitVec 5) (h1 : r1.toNat < 31) (h2 : r2.toNat < 31)
    (hs1 : secretGpr (k + 1) r1.toNat = true) (hs2 : secretGpr (k + 1) r2.toNat = true) :
    HSub2 k r1 r2 := by
  intro l hl
  have hA := CT0WAlu.hsub_of k r1 h1 hs1 l hl
  refine ⟨hA, ?_⟩
  obtain ⟨_, hkeep⟩ := List.mem_filter.mp hl
  simp only [IsaWitness.Forms.Impl.LdstKit.xFp, h2, dite_true, List.all_cons, List.all_nil,
    Bool.and_true, Bool.not_eq_true']
  cases l with
  | gpr i =>
    simp only [IsaWitness.Std.Loc.overlaps, beq_eq_false_iff_ne, ne_eq,
      IsaWitness.Std.Loc.gpr.injEq]
    intro h
    subst h
    simp only [ltbKeep] at hkeep
    rw [hs2] at hkeep
    exact absurd hkeep (by decide)
  | _ => rfl

theorem hsub_0 : HSub2 0 8#5 11#5 :=
  hsub2_of 0 8#5 11#5 (by decide) (by decide) (by decide) (by decide)
theorem hsub_1 : HSub2 1 9#5 10#5 :=
  hsub2_of 1 9#5 10#5 (by decide) (by decide) (by decide) (by decide)
theorem hsub_12 : HSub2 12 13#5 14#5 :=
  hsub2_of 12 13#5 14#5 (by decide) (by decide) (by decide) (by decide)
theorem hsub_15 : HSub2 15 12#5 9#5 :=
  hsub2_of 15 12#5 9#5 (by decide) (by decide) (by decide) (by decide)

/-! ## The template -/

variable {base pa pb sec r0}
variable {real : Type} [SailReal real]

/-- **The `LDP` template**: `O9bWordL k x` from the word's encoding facts, the public-set facts,
the closure facts of `ltbIX k` and its two `X` frames. -/
theorem o9bL_ldp (k : Nat) (x : Impl.Forms.LoadStore.LdpOffset.Fields)
    (hw : LdpEnc (words k) x) (hsub : HSub2 k x.Rt x.Rt2)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ ltbPub k)
    (hJ : LdpCoreInv r0 (ltbIX base pa pb sec r0 k))
    (hY1 : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs })
    (hY2 : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k
        { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs }) :
    O9bWordL base pa pb sec r0 real k x := by
  have hrule := ldpWord_card (real := real) (pubMem := fun p => ¬ sec p)
    (R := fun s => s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)
    (words k) x hw (feat_mem k) (pc_mem k) (fun _ hl hn => cyc_mem k hl hn) (igp_mem k) hRn hJ
    hY1 hY2 (fun s h hr => ready_of (by decide) rfl h hr) (fun s h => btype_of h)
  unfold O9bWordL
  refine CertiFFI.Card.Bridge.Base.Tools.Export.InstructionFacts.STwoRun.mono
    (CertiFFI.Card.Rules.Release.Export.CT0AluCard.slab_le_refl _)
    (CertiFFI.Card.Rules.Release.Export.CT0AluCard.slab_le_refl _) ?_
    (fun _ _ h => h) hrule
  intro s s' h
  refine ⟨⟨fun l hl => h.1.regs l ?_, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩,
    ⟨h.2.1.1.1.1, h.2.1.1.2.2.2⟩, ⟨h.2.2.1.1.1, h.2.2.1.2.2.2⟩⟩
  obtain ⟨⟨hl0, h1⟩, h2⟩ := hsub l hl
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hl0, h1⟩, h2⟩

/-! ## The four words -/

theorem o9bL_0 : O9bLFrom (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0)
    (real := real) 0 x0w :=
  o9bL_ldp 0 x0w words_0 hsub_0 (by decide)

theorem o9bL_1 : O9bLFrom (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0)
    (real := real) 1 x1w :=
  o9bL_ldp 1 x1w words_1 hsub_1 (by decide)

theorem o9bL_12 : O9bLFrom (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0)
    (real := real) 12 x12w :=
  o9bL_ldp 12 x12w words_12 hsub_12 (by decide)

theorem o9bL_15 : O9bLFrom (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0)
    (real := real) 15 x15w :=
  o9bL_ldp 15 x15w words_15 hsub_15 (by decide)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT
