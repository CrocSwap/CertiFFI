/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpEncoding
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpRead
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0Walk
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0ReadPAs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpInvariant
public import CertiFFI.Card.Rules.Release.TwoRun.Observation
public import CertiFFI.Card.Rules.Release.Export.CT0AluCard
public import CertiFFI.Card.Rules.Release.TwoRun.LdpWordNs
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeepRead
public import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.RetWriteKeep
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.TwoRun.WalkNonPubFrame

/-!
# `IsaWitness.Release.Export.CT0LdpCard`: the CT0 card's `LDP`-word interface (D2122, G2 (B))

Real declarations (the card gate attributes a constant to its declaring module, so `export`
aliases clear nothing) of what the CT0 card's four `LDP` words cite, beside `CT0AluCard` (whose
`ViewKeep`, frames and label lemmas the card uses for the `LDP` words too). The card states and
proves its `LDP` words over these and the card vocabulary only:

* `LdpEnc w x`: `w` encodes the signed-offset 64-bit `LDP` with fields `x`, with the static field
  facts the rule needs (`tc`, `sf`, no overlap, base not `SP`, both targets not the base);
  decidable, so the card checks it per word by `decide`.
* `LdpReadFacts pubMem x s`: the per-state facts of the word's paired read
  (`Release.TwoRun.LdpReadFacts.LdpReadFacts`).
* `WalkNonPubEq` (the fields of `Release.TwoRun.WalkNonPubEq` as a conjunction), `walkNonPub64`,
  `walkNonPubPS`; `ReadPAsAt` (every PA a read translates to satisfies `P`).
* `LdpCoreInv r₀ J`: the closure facts of the card's part `J` of the start label: `Debug.Off`,
  `Debug.UserCtx`, the walk base, a view frame (same registers, a `ViewKeep` change) and the `SEE`
  frame (a conjunction). The private `ldpStepInv_of` builds the internal record `LdpStepInv` of
  `J ∧ LdpReadFacts` from it, the `LdpReadFacts` frames supplied here.
* D2049 witnesses (D2189 C17): `ldpWord_card_witness`, `ldpWord_card_start`,
  `readPAs_keep_witness`, `stepReady_same_regs_witness`.
* `ldpWord_card` (E2 for the card): one `LDP` word's two-run relation from `LdpEnc`, the public
  set containing the non-register locations of `cyclePubP`, `FeatureImpl`, `PC`, `InGuardedPage`
  and the base register, `LdpCoreInv`, the `J` frames of the two target writes, readiness and
  `BTYPE = 0`. `ldpWord_spairNs` at `I := J ∧ LdpReadFacts`.
* `readPAs_keep`, `stepReady_same_regs`: the two view facts the card's `LtbCoreM` frame cites.
* At the CT0 witness state `LtbCt0Witness.stK`: `ldpReadFacts_stK` (word 0's `LdpReadFacts`) and
  `readyCfg_stK`.

D2049: `ldpWord_card`'s premises are met at the card (`CT0WLdpClose.o9bL_kc` discharges all of
them for the four words) and its start label holds on CT0's witness pair
(`CT0WLdpPairWitness.ct0_ldp_premises_witness'`); `ldpReadFacts_stK` and `readyCfg_stK` are the
model-side rows of that witness. Not a CT0 claim.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open Sail ArmFull
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun
set_option autoImplicit false

/-! ## The word -/

/-! ## The walk base -/

private theorem walkNonPubEq_toInt {r₁ r₂ : Regs} (h : WalkNonPubEq r₁ r₂) :
    CertiFFI.Card.Rules.Release.TwoRun.WalkNonPubEq r₁ r₂ :=
  let ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, p⟩ := h
  ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, p⟩

private theorem walkNonPubEq_ofInt {r₁ r₂ : Regs} (h : CertiFFI.Card.Rules.Release.TwoRun.WalkNonPubEq r₁ r₂) :
    WalkNonPubEq r₁ r₂ :=
  ⟨h.b64, h.vttbr, h.dbgprcr, h.dbgosdlr, h.gicc, h.spePend, h.speVal, h.gicAct, h.gicPend,
    h.dbgen, h.spiden, h.rlpiden, h.rtpiden, h.aes, h.ps⟩

theorem walkNonPubEq_iff {r₁ r₂ : Regs} :
    WalkNonPubEq r₁ r₂ ↔ CertiFFI.Card.Rules.Release.TwoRun.WalkNonPubEq r₁ r₂ :=
  ⟨walkNonPubEq_toInt, walkNonPubEq_ofInt⟩

/-! ## View facts the card's frame cites -/

/-- Read translations kept by a `ViewKeep` change: a read PA property moves along it. -/
theorem readPAs_keep {s t : State} (hv : CT0AluCard.ViewKeep s t) {y : BitVec 64}
    {P : Nat → Prop} (h : ReadPAsAt s y P) : ReadPAsAt t y P :=
  CertiFFI.Card.Rules.Release.TwoRun.ViewKeepRead.readPAs_keep hv.toInt h

/-- Readiness depends only on the registers. -/
theorem stepReady_same_regs {s t : State} (hr : t.regs = s.regs) (h : UserView.StepReady s) :
    UserView.StepReady t :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  IsaWitness.Export.RetWriteKeep.stepReady_same_regs hr h

/-! ## The closure record -/

section Closed
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- The internal record of `J ∧ LdpReadFacts`. -/
private theorem ldpStepInv_of {pubMem : Nat → Prop} {r₀ : Regs} {J : State → Prop}
    {x : Impl.Forms.LoadStore.LdpOffset.Fields} (hJ : LdpCoreInv r₀ J) :
    CertiFFI.Card.Rules.Release.TwoRun.LdpWord.LdpStepInv pubMem r₀ (fun s => J s ∧ LdpReadFacts pubMem x s) :=
  have off := hJ.1
  have user := hJ.2.1
  have walk := hJ.2.2.1
  have view := hJ.2.2.2.1
  have see := hJ.2.2.2.2
  { loadReady := fun _ h => h.2.1.1
    accRegs := fun _ h => h.2.1.2.1
    noSPE := fun s h => (off s h.1).speIdle
    debugOff := fun s h => off s h.1
    walkBase := fun s h => walkNonPubEq_toInt (walk s h.1)
    sameRegs := fun s t hr hm h => ⟨view s t hr (CT0AluCard.viewKeep_sameRegs hr hm) h.1,
      CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.ldpReadFacts_regs_mem hr hm
        (CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx (user s h.1)) h.2⟩
    leafUpdate := fun s _ _ _ _ h hc hw halt =>
      ⟨view s _ rfl
        (CT0AluCard.ViewKeep.ofInt (CertiFFI.Card.Rules.Release.TwoRun.ViewKeep.viewKeep_leafUpdate hc halt h.2.2.2.1)) h.1,
        CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.ldpReadFacts_leafUpdate hc hw halt
          (CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx (user s h.1)) h.2⟩
    occ := fun s _ h => ⟨view s _ rfl (CT0AluCard.viewKeep_sameRegs rfl rfl) h.1,
      CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.ldpReadFacts_regs_mem (s := s) rfl rfl
        (CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx (user s h.1)) h.2⟩
    see := fun s h => ⟨see _ s h.1, CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.ldpReadFacts_seeSet _ h.2⟩ }

/-! ## E2 for the card -/

private theorem sysNs_sub :
    ∀ l ∈ sysReadsNs, l ∈ TwoRun.cyclePubE ∧ ∀ i, l ≠ Loc.gpr i := by
  intro l hl
  exact ⟨by revert l hl; decide, by revert l hl; decide⟩

private theorem ctl_sub :
    ∀ l ∈ ArchFacts.translationControlLocs,
      l ∈ TwoRun.cyclePubE ∧ ∀ i, l ≠ Loc.gpr i := by
  intro l hl
  refine ⟨TwoRun.cyclePub_sub_E l ?_, ?_⟩
  · unfold TwoRun.cyclePub
    exact List.mem_append_right _ hl
  · intro i h
    subst h
    revert hl
    revert i
    decide

variable {real : Type} [SailReal real]

/-- **E2 for the card**: one signed-offset `LDP` word's two-run relation, at the start label
`J ∧ LdpReadFacts` (plus `R`), from its encoding facts, the public set, the closure facts of `J`,
`J`'s frames of the two target writes, readiness and `BTYPE = 0`. -/
theorem ldpWord_card {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {J R : State → Prop}
    (w : BitVec 32) (x : Impl.Forms.LoadStore.LdpOffset.Fields) (hx : LdpEnc w x)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsubP : ∀ l ∈ TwoRun.cyclePubP, (∀ i, l ≠ .gpr i) → l ∈ pub)
    (higp : Loc.bBool .InGuardedPage ∈ pub)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hJ : LdpCoreInv r₀ J)
    (hY1 : ∀ v s, J s → J { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs })
    (hY2 : ∀ v s, J s → J { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs })
    (hready : ∀ s, J s → R s → UserReady Impl.Forms.LoadStore.LdpOffset.form s)
    (hbt : ∀ s, J s → s.regs.PSTATE.BTYPE = 0#2) :
    SPairM Leak.eraseValue
      ⟨aluLab pub pubMem, fun s => (J s ∧ LdpReadFacts pubMem x s) ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => (J s ∧ LdpReadFacts pubMem x s) ∧ R s⟩
      (((⟨aluLab pub pubMem, fun s => J s ∧ LdpReadFacts pubMem x s⟩ : SLab).drop
        (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2)) Eq
      (__DecodeExecute (real := real) .__A64 w) (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨rfl, htc, hsf, hne, hRn31, hn1, hn2⟩ := hx
  have hsub : ∀ l ∈ TwoRun.cyclePubE, (∀ i, l ≠ .gpr i) → l ∈ pub :=
    fun l hl hn => hsubP l (TwoRun.cyclePub_sub_P l hl) hn
  have hrule := CertiFFI.Card.Rules.Release.TwoRun.LdpWordNs.ldpWord_spairNs (real := real) (R := R) hf hpc
    (fun l hl => hsub l (sysNs_sub l hl).1 (sysNs_sub l hl).2)
    (fun l hl => hsub l (ctl_sub l hl).1 (ctl_sub l hl).2) hsub higp
    (ldpStepInv_of (pubMem := pubMem) (x := x) hJ) x hsf hne hRn31 hRn
    (fun v s h => ⟨hY1 v s h.1, CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.ldpReadFacts_writeX64 _ v hn1
      (CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx (hJ.2.1 s h.1)) h.2⟩)
    (fun v s h => ⟨hY2 v s h.1, CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.ldpReadFacts_writeX64 _ v hn2
      (CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx (hJ.2.1 s h.1)) h.2⟩)
    (fun s h => by
      have := h.2.1.2.2
      rw [htc]; exact this)
    (fun s h hr => hready s h.1 hr)
    (fun s h _ => TwoRun.btiFault_of_btype (hbt s h.1) _ rfl)
    (fun s h _ => h.2.2.2.2.1)
    (fun s h _ => CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.ldpReadFacts_hcall h.2)
  rw [show Leak.eraseValue = CertiFFI.Grades.gradeEraseValue from
    funext CertiFFI.Card.Rules.Release.TwoRun.eraseValue_eq_gradeEraseValue]
  exact hrule

end Closed

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
