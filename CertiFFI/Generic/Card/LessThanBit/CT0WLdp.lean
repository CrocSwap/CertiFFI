/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0WAlu
public import IsaWitness.Release.Export.TwoRunCycleLdpR

/-! # `LessThanBit.CT0WLdp`: the card's four LDP words and their O9b reduction

Words 0, 1, 12 and 15 of `lessThanBit` are `LDP` (64-bit, signed offset) loads of limb pairs:
`ldp x8, x11, [x1, #8]`, `ldp x9, x10, [x0, #8]`, `ldp x13, x14, [x0, #24]` and
`ldp x12, x9, [x1, #24]`. `words_k` gives each as `LdpOffset`'s encoding of explicit fields
(`decide`). `o9b_ldp` reduces `O9bWord k` for such a word to the premises of
`Release.TwoRun.ldp_decodeExecute_spairW` at `I := LtbCoreM ∧ (x0, x1)` (the `I` part of
`ltbS k`) and `R := PC ∧ SEE = -1`, plus the public-set inclusion `hsub2` (both loaded registers
are secret at word `k + 1`). The rule asks per-state `LoadReady` and `WalkRegsEq` of related pairs
(not `LoadTableInv`'s shared baseline, which `cyclePubE` labels cannot give). The offsets 8 and 24
make every read cross a 16-byte quantity (`¬ inQuantity16`): the half-split branch.
-/

@[expose] public section
open IsaWitness.Forms
namespace CertiFFI.Generic.Card.LessThanBit.CT0WLdp
set_option autoImplicit false

/-- Word 0: `LDP x8, x11, [x1, #8]` (`0xa940ac28`). -/
def x0w : Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩

theorem words_0 : words 0 = Impl.Forms.LoadStore.LdpOffset.data.encode x0w := by decide

/-- Word 1: `LDP x9, x10, [x0, #8]` (`0xa940a809`). -/
def x1w : Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩

theorem words_1 : words 1 = Impl.Forms.LoadStore.LdpOffset.data.encode x1w := by decide

/-- Word 12: `LDP x13, x14, [x0, #24]` (`0xa941b80d`). -/
def x12w : Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩

theorem words_12 : words 12 = Impl.Forms.LoadStore.LdpOffset.data.encode x12w := by decide

/-- Word 15: `LDP x12, x9, [x1, #24]` (`0xa941a42c`). -/
def x15w : Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩

theorem words_15 : words 15 = Impl.Forms.LoadStore.LdpOffset.data.encode x15w := by decide

/-! ## Public-set inclusion for two written registers -/

/-- The next public set stays inside the current one minus the two written registers. -/
def HSub2 (k : Nat) (r1 r2 : BitVec 5) : Prop :=
  ∀ l ∈ ltbPub (k + 1), (l ∈ ltbPub k ∧
    (IsaWitness.Forms.Impl.LdstKit.xFp r1).all (fun w => !w.overlaps l) = true) ∧
    (IsaWitness.Forms.Impl.LdstKit.xFp r2).all (fun w => !w.overlaps l) = true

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

/-! ## Wiring `ldp_decodeExecute_spairW` into `O9bWord` -/

open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr IsaWitness.Std.Grades IsaWitness.Forms.TwoRun

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (real : Type) [SailReal real]

/-- The `I` part of `ltbS k`. -/
def ltbI (k : Nat) (s : State) : Prop :=
  LtbCoreM base pa pb sec r0 s ∧ (k < 33 → s.regs.gpr[0] = pa ∧ s.regs.gpr[1] = pb)

/-- The `R` part of `ltbS k`. -/
def ltbR (k : Nat) (s : State) : Prop :=
  s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1

/-- **O9b for an LDP word**: `ldp_decodeExecute_spairW`'s premises at `ltbS k`'s `I`/`R` split
give `O9bWord k`. -/
theorem o9b_ldp (k : Nat) (x : Impl.Forms.LoadStore.LdpOffset.Fields)
    (hw : words k = Impl.Forms.LoadStore.LdpOffset.data.encode x)
    (hsub : HSub2 k x.Rt x.Rt2)
    (hf : Loc.field .FeatureImpl ∈ ltbPub k) (hpc : Loc.field ._PC ∈ ltbPub k)
    (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ ltbPub k)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ ltbPub k)
    (hLR : ∀ s, ltbI base pa pb sec r0 k s → LoadReady (fun p => ¬ sec p) s)
    (hwalk : ∀ s₁ s₂, SLow ⟨aluLab (ltbPub k) (fun p => ¬ sec p), ltbI base pa pb sec r0 k⟩
      s₁ s₂ → WalkRegsEq s₁.regs s₂.regs)
    (hYeq : ∀ s t : State, t.regs = s.regs → t.mem = s.mem →
      ltbI base pa pb sec r0 k s → ltbI base pa pb sec r0 k t)
    (hYup : ∀ (s : State) (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access)
      (alt : Translate.Alt), ltbI base pa pb sec r0 k s → Translate.cfgAt s va = some c →
      acc.write = false → alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts →
      ltbI base pa pb sec r0 k { s with mem := Translate.applyUpdate c.ee s.mem alt.update })
    (hocc : SInvOccIndep (ltbI base pa pb sec r0 k))
    (hYsee : ∀ s, ltbI base pa pb sec r0 k s → ltbI base pa pb sec r0 k
      { s with regs := Register.SEE.set Impl.Forms.LoadStore.LdpOffset.form.seeIndex s.regs })
    (hnoSPE : ∀ s, ltbI base pa pb sec r0 k s → Register.SPESampleInFlight.get s.regs = false)
    (hY1 : ∀ v s, ltbI base pa pb sec r0 k s → ltbI base pa pb sec r0 k
      { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs })
    (hY2 : ∀ v s, ltbI base pa pb sec r0 k s → ltbI base pa pb sec r0 k
      { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs })
    (hP : ∀ s, ltbI base pa pb sec r0 k s → AccRegsOk s.regs)
    (haligned : ∀ s, ltbI base pa pb sec r0 k s →
      PairAlignedInScopeAtP ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) +
          Impl.Forms.LoadStore.LdpOffset.offset x)
        (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpOffset.dsz x))
        (Impl.Forms.LoadStore.LdpOffset.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab (ltbPub k) (fun p => ¬ sec p),
        ltbI base pa pb sec r0 k⟩
      ⟨aluLab (ltbPub k) (fun p => ¬ sec p), ltbI base pa pb sec r0 k⟩
      ⟨aluLab (ltbPub k) (fun p => ¬ sec p), ltbI base pa pb sec r0 k⟩ Eq
      (IsaWitness.Std.Call.exc Exc.spAlignmentFault).run
        (IsaWitness.Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue
      ⟨aluLab (ltbPub k) (fun p => ¬ sec p), ltbI base pa pb sec r0 k⟩)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ ltbPub k)
    (hhalt : ∀ s, ltbI base pa pb sec r0 k s → haltedAt s.regs = false)
    (hready : ∀ s, ltbI base pa pb sec r0 k s → ltbR base k s →
      UserReady Impl.Forms.LoadStore.LdpOffset.form s)
    (hnoerr : ∀ (pc : Int) s e t, ltbI base pa pb sec r0 k s → ltbR base k s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpOffset.data.encode x) :
        SailM Unit) s = .error e t → False) :
    O9bWord base pa pb sec r0 real k := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have her : IsaWitness.Std.Leak.eraseValue = gradeEraseValue :=
    funext eraseValue_eq_gradeEraseValue
  have hrule := ldp_decodeExecute_spairW (real := real) (R := ltbR base k) hf hpc hsys hctl x
    hLR hwalk hYeq hYup hocc hYsee hnoSPE hY1 hY2 hP haligned hexc hundef hRn hhalt hready hnoerr
  unfold O9bWord
  rw [hw, her]
  refine SPairM.mono (SLab.Le.refl _) (SLab.Le.refl _) ?_ (fun _ _ h => h) hrule
  intro s s' h
  refine ⟨⟨fun l hl => h.1.regs l ?_, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩,
    h.2.1.1, h.2.2.1⟩
  obtain ⟨⟨hl0, h1⟩, h2⟩ := hsub l hl
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hl0, h1⟩, h2⟩

end CertiFFI.Generic.Card.LessThanBit.CT0WLdp
