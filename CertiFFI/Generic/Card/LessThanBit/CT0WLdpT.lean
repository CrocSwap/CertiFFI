/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0WAluX
public import IsaWitness.Release.Export.CT0LdpWord
public import IsaWitness.Release.Export.CT0LdpWordNs

/-! # `LessThanBit.CT0WLdpT`: the card's four `LDP` words (D2122 LDP template)

Words 0, 1, 12 and 15 of `lessThanBit` are 64-bit signed-offset `LDP` loads of limb pairs:
`ldp x8, x11, [x1, #8]`, `ldp x9, x10, [x0, #8]`, `ldp x13, x14, [x0, #24]` and
`ldp x12, x9, [x1, #24]` (VAs `pb + 8`, `pa + 8`, `pa + 24`, `pb + 24`).

Card-level assembly only (no model reasoning): `o9bL_ldp` instantiates the IsaWitness rule
`ldpWord_spairNs` (`Release.Export.CT0LdpWordNs`; `SPESampleSubclass` stays secret) at the
word's start label `ltbSL k x`, whose `I` part is `ltbIX k` (the ALU words' `I`) plus `LdpX x` =
`LdpReadFacts`, the per-state facts the paired read needs (`LdpScope` of the pair's VA,
`DataMemoryBacked`, `ReadDescDisjoint`, `FEAT_LSE2`, the VA below `2^55`, the 16 bytes readable
over Normal leaves). `hcall` is `ldpReadFacts_hcall`. The closure record `LdpStepInv` of
`ltbIL k x` and its two `X` frames are premises here; `CT0WLdpClose` supplies them.
`o9bL_0`, `o9bL_1`, `o9bL_12`, `o9bL_15` are the four instances.
-/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms
open IsaWitness.Release.TwoRun.LdpWord IsaWitness.Release.TwoRun.LdpReadOk
namespace CertiFFI.Generic.Card.LessThanBit.CT0WLdpT
open CertiFFI.Generic.Card.LessThanBit.CT0WAluX
set_option autoImplicit false

/-! ## The word table -/

/-- Word 0: `LDP x8, x11, [x1, #8]` (`0xa940ac28`). -/
def x0w : Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩
/-- Word 1: `LDP x9, x10, [x0, #8]` (`0xa940a809`). -/
def x1w : Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩
/-- Word 12: `LDP x13, x14, [x0, #24]` (`0xa941b80d`). -/
def x12w : Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩
/-- Word 15: `LDP x12, x9, [x1, #24]` (`0xa941a42c`). -/
def x15w : Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩

theorem words_0 : words 0 = Impl.Forms.LoadStore.LdpOffset.data.encode x0w := by decide
theorem words_1 : words 1 = Impl.Forms.LoadStore.LdpOffset.data.encode x1w := by decide
theorem words_12 : words 12 = Impl.Forms.LoadStore.LdpOffset.data.encode x12w := by decide
theorem words_15 : words 15 = Impl.Forms.LoadStore.LdpOffset.data.encode x15w := by decide

/-! ## Labels -/

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)

/-- The per-state facts an `LDP` word's paired read needs, at the word's own start state
(`LdpReadFacts`, `Release.Export.CT0LdpWordNs`). -/
abbrev LdpX (x : Impl.Forms.LoadStore.LdpOffset.Fields) (s : State) : Prop :=
  IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts (fun p => ¬ sec p) x s

/-- The `I` part of an `LDP` word's start label. -/
def ltbIL (k : Nat) (x : Impl.Forms.LoadStore.LdpOffset.Fields) (s : State) : Prop :=
  ltbIX base pa pb sec r0 k s ∧ LdpX sec x s

/-- An `LDP` word's step start label. -/
noncomputable def ltbSL (k : Nat) (x : Impl.Forms.LoadStore.LdpOffset.Fields) : SLab where
  lab := (ltbS base pa pb sec r0 k).lab
  sinv := fun s => ltbIL base pa pb sec r0 k x s ∧
    (s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)

/-- **O9b, `LDP` word `k`** at `ltbSL k x`. -/
def O9bWordL (real : Type) [SailReal real] (k : Nat)
    (x : Impl.Forms.LoadStore.LdpOffset.Fields) : Prop :=
  SPairM IsaWitness.Std.Leak.eraseValue (ltbSL base pa pb sec r0 k x)
    (ltbSL base pa pb sec r0 k x) (ltbES base pa pb sec r0 k) Eq
    (__DecodeExecute (real := real) .__A64 (words k) : SailM Unit)
    (__DecodeExecute (real := real) .__A64 (words k))

/-! ## Public-set inclusion for two written registers -/

/-- The next public set stays inside the current one minus the two written registers. -/
def HSub2 (k : Nat) (r1 r2 : BitVec 5) : Prop :=
  ∀ l ∈ ltbPub (k + 1), (l ∈ ltbPub k ∧
    (IsaWitness.Forms.Impl.LdstKit.xFp r1).all (fun w => !w.overlaps l) = true) ∧
    (IsaWitness.Forms.Impl.LdstKit.xFp r2).all (fun w => !w.overlaps l) = true

theorem cyc_mem (k : Nat) {l : Loc} (hl : l ∈ IsaWitness.Release.TwoRun.cyclePubE)
    (hn : ∀ i, l ≠ .gpr i) : l ∈ ltbPub k :=
  List.mem_filter.mpr ⟨List.mem_append_left _ (IsaWitness.Release.TwoRun.cyclePub_sub_P _ hl),
    ltbKeep_of_ne hn⟩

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

/-- The system-register reads but `SPESampleSubclass` are public at every step. -/
theorem sys_mem (k : Nat) : ∀ l ∈ IsaWitness.Forms.TwoRun.sysReadsNs, l ∈ ltbPub k := by
  intro l hl
  exact cyc_mem k (by revert l hl; decide) (by revert l hl; decide)

theorem ctl_cyc : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ IsaWitness.Release.TwoRun.cyclePubE :=
  fun l hl => IsaWitness.Release.TwoRun.cyclePub_sub_E l (by
    unfold IsaWitness.Release.TwoRun.cyclePub
    exact List.mem_append_right _ hl)

theorem ctl_ng : ∀ i : Fin 31, Loc.gpr i ∉ ArchFacts.translationControlLocs := by decide

/-- The translation controls are public at every step. -/
theorem ctl_mem (k : Nat) : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ ltbPub k :=
  fun l hl => cyc_mem k (ctl_cyc l hl) (fun i h => ctl_ng i (h ▸ hl))

/-! ## The template -/

variable {base pa pb sec r0}
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable {real : Type} [SailReal real]

/-- **The `LDP` template**: `O9bWordL k x` from the word's encoding, its static field and
public-set facts, the closure record of `ltbIL k x` and its two `X` frames. -/
theorem o9bL_ldp (k : Nat) (x : Impl.Forms.LoadStore.LdpOffset.Fields)
    (hw : words k = Impl.Forms.LoadStore.LdpOffset.data.encode x)
    (hsub : HSub2 k x.Rt x.Rt2)
    (hsys : ∀ l ∈ IsaWitness.Forms.TwoRun.sysReadsNs, l ∈ ltbPub k)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ ltbPub k)
    (hsf : x.sf = 1#1) (hne : Impl.Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRn31 : x.Rn.toNat ≠ 31) (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ ltbPub k)
    (htc : Impl.Forms.LoadStore.LdpOffset.tc x = true)
    (Inv : LdpStepInv (fun p => ¬ sec p) r0 (ltbIL base pa pb sec r0 k x))
    (hY1 : ∀ v s, ltbIL base pa pb sec r0 k x s →
      ltbIL base pa pb sec r0 k x { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs })
    (hY2 : ∀ v s, ltbIL base pa pb sec r0 k x s →
      ltbIL base pa pb sec r0 k x
        { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs }) :
    O9bWordL base pa pb sec r0 real k x := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have her : IsaWitness.Std.Leak.eraseValue = IsaWitness.Std.Grades.gradeEraseValue :=
    funext IsaWitness.Release.TwoRun.eraseValue_eq_gradeEraseValue
  have hrule := IsaWitness.Release.TwoRun.LdpWordNs.ldpWord_spairNs (real := real)
    (R := fun s => s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)
    (feat_mem k) (pc_mem k) hsys hctl (fun _ hl hn => cyc_mem k hl hn) (igp_mem k) Inv x hsf hne
    hRn31 hRn hY1 hY2
    (fun s h => by
      have := h.2.1.2.2
      rw [htc]; exact this)
    (fun s h hr => ready_of (by decide) rfl h.1 hr)
    (fun s h _ => IsaWitness.Release.TwoRun.btiFault_of_btype (btype_of h.1) _ rfl)
    (fun s h _ => h.2.2.2.2.1)
    (fun s h _ => IsaWitness.Release.TwoRun.LdpReadFacts.ldpReadFacts_hcall h.2)
  unfold O9bWordL
  rw [hw, her]
  refine SPairM.mono (SLab.Le.refl _) (SLab.Le.refl _) ?_ (fun _ _ h => h) hrule
  intro s s' h
  refine ⟨⟨fun l hl => h.1.regs l ?_, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩,
    h.2.1.1.1.1, h.2.2.1.1.1⟩
  obtain ⟨⟨hl0, h1⟩, h2⟩ := hsub l hl
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hl0, h1⟩, h2⟩

/-! ## The four words -/

/-- The template at word `k` with every static premise discharged: what is left is the closure
record of `ltbIL k x` and its two `X` frames. -/
abbrev O9bLFrom (k : Nat) (x : Impl.Forms.LoadStore.LdpOffset.Fields) : Prop :=
  LdpStepInv (fun p => ¬ sec p) r0 (ltbIL base pa pb sec r0 k x) →
  (∀ v s, ltbIL base pa pb sec r0 k x s →
    ltbIL base pa pb sec r0 k x { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs }) →
  (∀ v s, ltbIL base pa pb sec r0 k x s →
    ltbIL base pa pb sec r0 k x { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs }) →
  O9bWordL base pa pb sec r0 real k x

theorem o9bL_0 : O9bLFrom (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0)
    (real := real) 0 x0w :=
  o9bL_ldp 0 x0w words_0 hsub_0 (sys_mem 0) (ctl_mem 0) (by decide) (by decide) (by decide)
    (by decide) rfl

theorem o9bL_1 : O9bLFrom (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0)
    (real := real) 1 x1w :=
  o9bL_ldp 1 x1w words_1 hsub_1 (sys_mem 1) (ctl_mem 1) (by decide) (by decide) (by decide)
    (by decide) rfl

theorem o9bL_12 : O9bLFrom (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0)
    (real := real) 12 x12w :=
  o9bL_ldp 12 x12w words_12 hsub_12 (sys_mem 12) (ctl_mem 12) (by decide) (by decide) (by decide)
    (by decide) rfl

theorem o9bL_15 : O9bLFrom (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0)
    (real := real) 15 x15w :=
  o9bL_ldp 15 x15w words_15 hsub_15 (sys_mem 15) (ctl_mem 15) (by decide) (by decide) (by decide)
    (by decide) rfl

end CertiFFI.Generic.Card.LessThanBit.CT0WLdpT
