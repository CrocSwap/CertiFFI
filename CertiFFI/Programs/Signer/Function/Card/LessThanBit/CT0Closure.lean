/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.Export.InstructionFacts.TwoRun.FetchReadyFrame
public import CertiFFI.Card.Rules.Release.Export.CT0Frame
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
public import CertiFFI.Card.Rules.Release.Export.CT0AluCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0NsCard

/-! # `LessThanBit.CT0Closure`: the step labels' closure records, by assembly (D2122)

`LtbCoreM` is kept by a `SEE` write, an `X[d]` write and an unchanged-registers change: the views
(`CodeImage`, `LimbPAs`) move along `ViewKeep` (`CT0ViewDecode`), each register fact along its
`CT0Frame` frame. `ltbIX_rec k d` is the `AluStepInv` record of word `k`'s start label. -/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
open CertiFFI.Card.Rules.Release.Export.CT0AluCard
open IsaWitness.Forms
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Closure
set_option autoImplicit false

variable {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs}

theorem codeImage_keep {s t : State} (hv : ViewKeep s t) (h : CodeImage base s) :
    CodeImage base t :=
  fun j hj => hv.code _ _ _ _ _ (h j hj)

theorem limbPAs_keep {s t : State} (hv : ViewKeep s t) (hm : t.mem = s.mem) {p : BitVec 64}
    (h : LimbPAs p sec s) : LimbPAs p sec t := by
  intro i hi
  obtain ⟨a, b, d⟩ := h i hi
  refine ⟨by rw [hv.readByte]; exact a, hv.leaf _ b,
    fun c hct pa' u hok => d c ((hv.cfg _).symm.trans hct) pa' u ?_⟩
  have e : Translate.memOf t = Translate.memOf s := memOf_congr hm
  rwa [e] at hok

theorem ltbCoreM_seeSet {s : State} (v : Int) (h : LtbCoreM base pa pb sec r0 s) :
    LtbCoreM base pa pb sec r0 { s with regs := Register.SEE.set v s.regs } := by
  have hv := viewKeep_seeSet s v
  obtain ⟨hcode, hwb, hla, hlb, hoff, huser, hnmi, hqp, htme, hbtt, hed, hprof, hicnt, hemu⟩ := h
  exact ⟨codeImage_keep hv hcode, hwb, limbPAs_keep hv rfl hla, limbPAs_keep hv rfl hlb,
    CertiFFI.Card.Bridge.Release.Export.InstructionFacts.TwoRun.FetchReadyFrame.debugOff_seeSet' v hoff, (_root_.CertiFFI.Card.Rules.Release.Export.CT0AluCard.userCtx_seeSet s v).2 huser, hnmi, hqp, htme, hbtt, hed, hprof,
    hicnt, hemu⟩

theorem ltbCoreM_writeX64 {s : State} (d : BitVec 5) (x : BitVec 64)
    (h : LtbCoreM base pa pb sec r0 s) :
    LtbCoreM base pa pb sec r0
      { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs } := by
  have hv := viewKeep_writeX64 s d x
  have hcode := codeImage_keep hv h.1
  have hla := limbPAs_keep hv rfl h.2.2.1
  have hlb := limbPAs_keep hv rfl h.2.2.2.1
  have hoff := CertiFFI.Card.Bridge.Release.Export.InstructionFacts.TwoRun.FetchReadyFrame.debugOff_writeX64' d x h.2.2.2.2.1
  have huser := (_root_.CertiFFI.Card.Rules.Release.Export.CT0AluCard.userCtx_writeX64 s d x).2 h.2.2.2.2.2.1
  obtain ⟨-, hwb, -, -, -, -, hnmi, hqp, htme, hbtt, hed, hprof, hicnt, hemu⟩ := h
  obtain ⟨g, hg⟩ := _root_.CertiFFI.Card.Rules.Release.Export.CT0AluCard.writeX64_eq d x s.regs
  rw [hg] at hcode hla hlb hoff huser ⊢
  exact ⟨hcode, hwb, hla, hlb, hoff, huser, hnmi, hqp, htme, hbtt, hed, hprof, hicnt, hemu⟩

theorem ltbCoreM_occ : SInvOccIndep (LtbCoreM base pa pb sec r0) := by
  intro s f h
  have hv := viewKeep_sameRegs (s := s) (t := { s with choiceOcc := f s.choiceOcc }) rfl rfl
  obtain ⟨hcode, hwb, hla, hlb, hoff, huser, hnmi, hqp, htme, hbtt, hed, hprof, hicnt, hemu⟩ := h
  exact ⟨codeImage_keep hv hcode, hwb, limbPAs_keep hv rfl hla, limbPAs_keep hv rfl hlb,
    IsaWitness.Release.TwoRun.debugOff_same (s := s) rfl rfl rfl rfl hoff, IsaWitness.Release.TwoRun.userCtx_same (s := s) rfl huser, hnmi, hqp, htme, hbtt, hed, hprof,
    hicnt, hemu⟩

theorem readyCfg_seeSet {s : State} (v : Int) (h : ReadyCfg s) :
    ReadyCfg { s with regs := Register.SEE.set v s.regs } :=
  ⟨(_root_.CertiFFI.Card.Rules.Release.Export.CT0AluCard.implParams_seeSet v s.regs).2 h.1, (_root_.CertiFFI.Card.Rules.Release.Export.CT0AluCard.census_seeSet v s.regs).2 h.2.1,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0NsCard.nonSecure_seeSet v h.2.2⟩

theorem readyCfg_writeX64 {s : State} (d : BitVec 5) (x : BitVec 64) (h : ReadyCfg s) :
    ReadyCfg { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs } :=
  ⟨(_root_.CertiFFI.Card.Rules.Release.Export.CT0AluCard.implParams_writeX64 d x s.regs).2 h.1, (_root_.CertiFFI.Card.Rules.Release.Export.CT0AluCard.census_writeX64 d x s.regs).2 h.2.1,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0NsCard.nonSecure_writeX64 d x h.2.2⟩

/-- Word `k`'s start-label `I` part is an ALU closure record for destination `d` (which must not
be `x0`/`x1` before word 33). -/
theorem ltbIX_rec (k : Nat) (d : BitVec 5) (hd : k < 33 → d.toNat ≠ 0 ∧ d.toNat ≠ 1) :
    AluStepInv (ltbIX base pa pb sec r0 k) d where
  occ := ltbIX_occ ltbCoreM_occ
  see v s h := ltbIX_seeSet v (ltbCoreM_seeSet v h.1.1) (readyCfg_seeSet v h.2) h
  wx v s h := ltbIX_writeX64 d v hd (ltbCoreM_writeX64 d v h.1.1) (readyCfg_writeX64 d v h.2) h
  user _ h := h.1.1.2.2.2.2.2.1
  off _ h := h.1.1.2.2.2.2.1
  btype _ h := btype_of h
  impl _ h := h.2.1
  census _ h := h.2.2.1

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Closure
