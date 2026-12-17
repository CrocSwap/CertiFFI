/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0WLdpT
public import IsaWitness.Release.Export.CT0Frame
public import IsaWitness.Release.Export.CT0ViewDecode
public import IsaWitness.ModelIface.Step.Export.RetWriteKeep

/-! # `LessThanBit.CT0WLdpClose`: the `LDP` words' closure record and their O9b (D2122)

`ltbIL k x` (word `k`'s `LDP` start label's `I`) is an `LdpStepInv` record, by assembly of
IsaWitness frames: `LtbCoreM` moves along every `ViewKeep` change with the same registers (views
by `ViewKeep`, the limb PAs by `readPAs_keep`, the readiness facts by `stepReady_same_regs`), and
along `SEE` / `X[d]` writes; `ReadyCfg` and `x0`/`x1` by their register frames; `LdpReadFacts`
by its frames (`CT0LdpWordNs`). The walk base `WalkNonPubEq r0` is `LtbCoreM`'s `WalkBaseM r0`.
`o9bL_0c`, `o9bL_1c`, `o9bL_12c`, `o9bL_15c`: the four words' `O9bWordL`, premise-free. -/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.ViewKeep
open IsaWitness.Release.TwoRun.LdpReadFacts IsaWitness.Release.TwoRun.LdpWord
open CertiFFI.Generic.Card.LessThanBit.CT0WAluX CertiFFI.Generic.Card.LessThanBit.CT0WLdpT
namespace CertiFFI.Generic.Card.LessThanBit.CT0WLdpClose
set_option autoImplicit false

variable {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs}

/-! ## `LtbCoreM` along views -/

theorem stepReady_of_core {s : State} (h : LtbCoreM base pa pb sec r0 s) :
    UserView.StepReady s :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2.2.2.2.1⟩

theorem limbPAs_view {s t : State} (hv : ViewKeep s t) {p : BitVec 64} (h : LimbPAs p sec s) :
    LimbPAs p sec t := by
  intro i hi
  obtain ⟨a, b, d⟩ := h i hi
  exact ⟨by rw [hv.readByte]; exact a, hv.leaf _ b,
    IsaWitness.Release.TwoRun.ViewKeepRead.readPAs_keep hv d⟩

/-- `LtbCoreM` moves along a `ViewKeep` change with the same registers. -/
theorem ltbCoreM_view {s t : State} (hr : t.regs = s.regs) (hv : ViewKeep s t)
    (h : LtbCoreM base pa pb sec r0 s) : LtbCoreM base pa pb sec r0 t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hsr := IsaWitness.Export.RetWriteKeep.stepReady_same_regs hr (stepReady_of_core h)
  obtain ⟨hcode, hwb, hla, hlb, -, -, hnmi, hqp, htme, -, -, hprof, hicnt, -⟩ := h
  refine ⟨fun j hj => hv.code _ _ _ _ _ (hcode j hj), ?_, limbPAs_view hv hla,
    limbPAs_view hv hlb, hsr.off, hsr.user, ?_, ?_, ?_, hsr.btt, hsr.cycle.edesrZero, ?_, ?_,
    hsr.cycle.emulatorOff⟩ <;> (try unfold WalkBaseM) <;> rw [hr] <;> assumption

/-- A `SEE` write. -/
theorem ltbCoreM_seeSet {s : State} (v : Int) (h : LtbCoreM base pa pb sec r0 s) :
    LtbCoreM base pa pb sec r0 { s with regs := Register.SEE.set v s.regs } := by
  have hv := viewKeep_seeSet s v
  obtain ⟨hcode, hwb, hla, hlb, hoff, huser, hnmi, hqp, htme, hbtt, hed, hprof, hicnt, hemu⟩ := h
  exact ⟨fun j hj => hv.code _ _ _ _ _ (hcode j hj), hwb, limbPAs_view hv hla,
    limbPAs_view hv hlb, debugOff_seeSet' v hoff, (userCtx_seeSet s v).2 huser, hnmi, hqp, htme,
    hbtt, hed, hprof, hicnt, hemu⟩

/-- An `X[d]` write. -/
theorem ltbCoreM_writeX64 {s : State} (d : BitVec 5) (x : BitVec 64)
    (h : LtbCoreM base pa pb sec r0 s) :
    LtbCoreM base pa pb sec r0
      { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs } := by
  have hv := viewKeep_writeX64 s d x
  have hcode : CodeImage base _ := fun j hj => hv.code _ _ _ _ _ (h.1 j hj)
  have hla := limbPAs_view hv h.2.2.1
  have hlb := limbPAs_view hv h.2.2.2.1
  have hoff := debugOff_writeX64' d x h.2.2.2.2.1
  have huser := (userCtx_writeX64 s d x).2 h.2.2.2.2.2.1
  obtain ⟨-, hwb, -, -, -, -, hnmi, hqp, htme, hbtt, hed, hprof, hicnt, hemu⟩ := h
  obtain ⟨g, hg⟩ := writeX64_eq d x s.regs
  rw [hg] at hcode hla hlb hoff huser ⊢
  exact ⟨hcode, hwb, hla, hlb, hoff, huser, hnmi, hqp, htme, hbtt, hed, hprof, hicnt, hemu⟩

/-! ## The walk base -/

theorem walkOff_of_nonPub (reg : ArmFull.Bank_BitVec_64)
    (h : IsaWitness.Release.TwoRun.walkNonPub64 reg = true) : walkOff64 reg = true := by
  cases reg <;> first | rfl | exact absurd h (by decide)

theorem walkNonPubEq_of_core {s : State} (h : LtbCoreM base pa pb sec r0 s) :
    IsaWitness.Release.TwoRun.WalkNonPubEq r0 s.regs := by
  obtain ⟨b64, vt, dp, dl, gi, sp, sv, ga, gp, de, si, rl, rt, ae, ps⟩ := h.2.1
  exact ⟨fun reg hr => (b64 reg (walkOff_of_nonPub reg hr)).symm, vt.symm, dp.symm, dl.symm,
    gi.symm, sp.symm, sv.symm, ga.symm, gp.symm, de.symm, si.symm, rl.symm, rt.symm, ae.symm,
    ps.symm⟩

/-! ## The `LDP` start label's `I` part -/

theorem ltbIX_view {k : Nat} {s t : State} (hr : t.regs = s.regs) (hv : ViewKeep s t)
    (h : ltbIX base pa pb sec r0 k s) : ltbIX base pa pb sec r0 k t := by
  refine ⟨⟨ltbCoreM_view hr hv h.1.1, ?_⟩, ?_⟩
  · show k < 33 → t.regs.gpr[0] = pa ∧ t.regs.gpr[1] = pb
    rw [hr]; exact h.1.2
  · show ImplementationParametersWellFormed t.regs ∧ CensusReady t.regs
    rw [hr]; exact h.2

theorem bigEnd_of {k : Nat} {x : Impl.Forms.LoadStore.LdpOffset.Fields} {s : State}
    (h : ltbIL base pa pb sec r0 k x s) : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs :=
  bigEndPre_of_userCtx h.1.1.1.2.2.2.2.2.1

variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]

/-- The closure record of an `LDP` word's start label. -/
theorem ltbIL_rec [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    (k : Nat) (x : Impl.Forms.LoadStore.LdpOffset.Fields) :
    LdpStepInv (fun p => ¬ sec p) r0 (ltbIL base pa pb sec r0 k x) where
  loadReady _ h := h.2.1.1
  accRegs _ h := h.2.1.2.1
  noSPE _ h := h.1.1.1.2.2.2.2.1.speIdle
  debugOff _ h := h.1.1.1.2.2.2.2.1
  walkBase _ h := walkNonPubEq_of_core h.1.1.1
  sameRegs _ _ hr hm h := ⟨ltbIX_view hr (viewKeep_sameRegs hr hm) h.1,
    ldpReadFacts_regs_mem hr hm (bigEnd_of h) h.2⟩
  leafUpdate s _ _ _ _ h hc hw halt :=
    ⟨ltbIX_view (s := s) rfl (viewKeep_leafUpdate hc halt h.2.2.2.1) h.1,
      ldpReadFacts_leafUpdate hc hw halt (bigEnd_of h) h.2⟩
  occ s _ h := ⟨ltbIX_view (s := s) rfl (viewKeep_sameRegs rfl rfl) h.1,
    ldpReadFacts_regs_mem (s := s) rfl rfl (bigEnd_of h) h.2⟩
  see s h := ⟨ltbIX_seeSet _ (ltbCoreM_seeSet _ h.1.1.1)
      ⟨(implParams_seeSet _ s.regs).2 h.1.2.1, (census_seeSet _ s.regs).2 h.1.2.2⟩ h.1,
    ldpReadFacts_seeSet _ h.2⟩

/-- An `X[d]` write to neither the base, nor `x0`/`x1` before word 33. -/
theorem ltbIL_writeX64 {k : Nat} {x : Impl.Forms.LoadStore.LdpOffset.Fields} (d : BitVec 5)
    (hn : d ≠ x.Rn) (hd : k < 33 → d.toNat ≠ 0 ∧ d.toNat ≠ 1) :
    ∀ v s, ltbIL base pa pb sec r0 k x s →
      ltbIL base pa pb sec r0 k x { s with regs := Impl.Forms.AddSubShift.writeX64 d v s.regs } :=
  fun v s h => ⟨ltbIX_writeX64 d v hd (ltbCoreM_writeX64 d v h.1.1.1)
      ⟨(implParams_writeX64 d v s.regs).2 h.1.2.1, (census_writeX64 d v s.regs).2 h.1.2.2⟩ h.1,
    ldpReadFacts_writeX64 d v hn (bigEnd_of h) h.2⟩

/-! ## The four words, premise-free -/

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
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
variable {real : Type} [SailReal real]

theorem o9bL_0c : O9bWordL base pa pb sec r0 real 0 x0w :=
  o9bL_0 (ltbIL_rec 0 x0w) (ltbIL_writeX64 _ (by decide) (by decide))
    (ltbIL_writeX64 _ (by decide) (by decide))

theorem o9bL_1c : O9bWordL base pa pb sec r0 real 1 x1w :=
  o9bL_1 (ltbIL_rec 1 x1w) (ltbIL_writeX64 _ (by decide) (by decide))
    (ltbIL_writeX64 _ (by decide) (by decide))

theorem o9bL_12c : O9bWordL base pa pb sec r0 real 12 x12w :=
  o9bL_12 (ltbIL_rec 12 x12w) (ltbIL_writeX64 _ (by decide) (by decide))
    (ltbIL_writeX64 _ (by decide) (by decide))

theorem o9bL_15c : O9bWordL base pa pb sec r0 real 15 x15w :=
  o9bL_15 (ltbIL_rec 15 x15w) (ltbIL_writeX64 _ (by decide) (by decide))
    (ltbIL_writeX64 _ (by decide) (by decide))

end CertiFFI.Generic.Card.LessThanBit.CT0WLdpClose
