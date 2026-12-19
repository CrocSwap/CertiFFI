/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0HundCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0FetchWord
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.AluWordWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.DecodeNoErrRetWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.DecodeNoErrWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCardWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCardWitness

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0HundCard
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Forms
set_option autoImplicit false

/-! ## D2049 witnesses (D2189 C17, `tools/d2049-witnesses.tsv`)

Every hypothesis set above holds together at the CT0 example state `LtbCt0Witness.stK true`
(`SEE = -1` there). Parametric in `real` (C17 hoists the `SailReal`/`Laws` binders). -/
section witness
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.AluWordWitness
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun (ornX ubfmX decodeNoErr_nonvacuous)

private theorem see_stK : Register.SEE.get (stK true).regs = -1 := by
  rw [regs_stK]; decide +kernel

private theorem aluI : CT0AluCard.AluStepInv IsaWitness.Release.TwoRun.AluWord.AluBase 12#5 :=
  CT0AluCard.AluStepInv.ofInt (IsaWitness.Release.TwoRun.AluWord.aluBase_stepInv _)

theorem fetchPrefix_ok_witness :
    ∃ (pubMem : Nat → Prop) (t : State) (b0 b1 b2 b3 : BitVec 8),
      IsaWitness.Release.TwoRun.FetchReady pubMem t ∧ CodeAtPC t t.regs._PC b0 b1 b2 b3 := by
  obtain ⟨pubMem, u, -, b0, b1, b2, b3, -, hr, hc, -⟩ := CT0FetchWord.fetch_eq_of_fetchReady_witness
  exact ⟨pubMem, u, b0, b1, b2, b3, hr, hc⟩

theorem pmuEvent_ok_witness :
    ∃ (_ev : BitVec 16) (u : State), Debug.Off u ∧ Debug.UserCtx u :=
  ⟨0, stK true, off true, user true⟩

theorem spePre_ok_witness : ∃ u : State, Debug.Off u := ⟨stK true, off true⟩

theorem userMid_eq_witness :
    ∃ (_w : BitVec 32) (u : State), Register.__emulator_termination_opcode.get u.regs = none :=
  ⟨0, stK true, by rw [regs_stK]; decide +kernel⟩

theorem decodeExecute_ok_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real], ∃ (w : BitVec 32) (s : State),
      Debug.Off s ∧
        ∀ pc : Int, ∃ t, (__DecodeA64 (real := real) pc w : SailM Unit) s = .ok () t :=
  fun {_} _ _ => ⟨_, stK true, off true, fun pc =>
    IsaWitness.Release.TwoRun.ornShift_decode_ok ornX (decodeNoErr_nonvacuous true).2.2.2.1 pc
      (decodeNoErr_nonvacuous true).1
      (IsaWitness.Release.TwoRun.btiFault_of_btype (decodeNoErr_nonvacuous true).2.2.1)⟩

theorem aluDecodeExecute_ok_add_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (I : State → Prop) (x : Impl.Forms.AddSubShift.Fields) (s : State),
        Impl.Forms.AddSubShift.bad x = false ∧
        CT0AluCard.AluStepInv I x.Rd ∧ I s ∧ Register.SEE.get s.regs = -1 :=
  fun {_} _ _ => ⟨_,
    { sf := 1#1, shift := 0#2, Rm := 9#5, imm6 := 0#6, Rn := 8#5, Rd := 12#5 },
    stK true, by decide, aluI, aluBase_stK true, see_stK⟩

theorem aluDecodeExecute_ok_sub_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (I : State → Prop) (x : Impl.Forms.AddSubShift.Fields) (s : State),
        Impl.Forms.AddSubShift.bad x = false ∧
        CT0AluCard.AluStepInv I x.Rd ∧ I s ∧ Register.SEE.get s.regs = -1 :=
  fun {_} _ _ => ⟨_,
    { sf := 1#1, shift := 0#2, Rm := 9#5, imm6 := 0#6, Rn := 8#5, Rd := 12#5 },
    stK true, by decide, aluI, aluBase_stK true, see_stK⟩

theorem aluDecodeExecute_ok_and_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (I : State → Prop) (x : Impl.Forms.LogicalShift.And.Fields) (s : State),
        Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.And.operands x) = false ∧
        CT0AluCard.AluStepInv I x.Rd ∧ I s ∧ Register.SEE.get s.regs = -1 :=
  fun {_} _ _ => ⟨_,
    { sf := 1#1, shift := 0#2, Rm := 9#5, imm6 := 0#6, Rn := 8#5, Rd := 12#5 },
    stK true, by decide, aluI, aluBase_stK true, see_stK⟩

theorem aluDecodeExecute_ok_bic_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (I : State → Prop) (x : Impl.Forms.LogicalShift.Bic.Fields) (s : State),
        Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Bic.operands x) = false ∧
        CT0AluCard.AluStepInv I x.Rd ∧ I s ∧ Register.SEE.get s.regs = -1 :=
  fun {_} _ _ => ⟨_,
    { sf := 1#1, shift := 0#2, Rm := 9#5, imm6 := 0#6, Rn := 8#5, Rd := 12#5 },
    stK true, by decide, aluI, aluBase_stK true, see_stK⟩

theorem aluDecodeExecute_ok_orn_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (I : State → Prop) (x : Impl.Forms.LogicalShift.Orn.Fields) (s : State),
        Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orn.operands x) = false ∧
        CT0AluCard.AluStepInv I x.Rd ∧ I s ∧ Register.SEE.get s.regs = -1 :=
  fun {_} _ _ => ⟨_,
    { sf := 1#1, shift := 0#2, Rm := 9#5, imm6 := 0#6, Rn := 8#5, Rd := 12#5 },
    stK true, by decide, aluI, aluBase_stK true, see_stK⟩

theorem aluDecodeExecute_ok_orr_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (I : State → Prop) (x : Impl.Forms.LogicalShift.Orr.Fields) (s : State),
        Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orr.operands x) = false ∧
        CT0AluCard.AluStepInv I x.Rd ∧ I s ∧ Register.SEE.get s.regs = -1 :=
  fun {_} _ _ => ⟨_,
    { sf := 1#1, shift := 0#2, Rm := 9#5, imm6 := 0#6, Rn := 8#5, Rd := 12#5 },
    stK true, by decide, aluI, aluBase_stK true, see_stK⟩

theorem aluDecodeExecute_ok_ubfm_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (I : State → Prop) (x : Impl.Forms.MaskImmediate.Fields) (s : State),
        Impl.Forms.Bitfield.wrongFields x = false ∧
        (Impl.Forms.Bitfield.masks x).isSome = true ∧
        CT0AluCard.AluStepInv I x.Rd ∧ I s ∧ Register.SEE.get s.regs = -1 :=
  fun {_} _ _ => ⟨_, ubfmX, stK true, (decodeNoErr_nonvacuous true).2.2.2.2.1,
    (decodeNoErr_nonvacuous true).2.2.2.2.2.1,
    CT0AluCard.AluStepInv.ofInt (IsaWitness.Release.TwoRun.AluWord.aluBase_stepInv _),
    aluBase_stK true, see_stK⟩

theorem retDecodeExecute_ok_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (I : State → Prop) (_x : Impl.Forms.Branch.RET.Fields) (s : State),
        CT0RetCard.RetStepInvF I ∧ I s ∧ Register.SEE.get s.regs = -1 ∧
        s.regs.PSTATE.BTYPE = 0#2 ∧ featureAt s.regs .FEAT_GCS = false :=
  fun {_} _ _ => ⟨_, CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWord.retX30, stK true, CT0RetCard.retBaseF_stepInvF,
    CT0RetCard.retBaseF_stK true, see_stK,
    (CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.retDecodeNoErr_nonvacuous true).2.2.1,
    (CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.retDecodeNoErr_nonvacuous true).2.2.2⟩

theorem ldpDecodeExecute_ok_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (pubMem : Nat → Prop) (w : BitVec 32) (x : Impl.Forms.LoadStore.LdpOffset.Fields)
        (s : State), CT0LdpCard.LdpEnc w x ∧ CT0LdpCard.LdpReadFacts pubMem x s ∧
        UserReady Impl.Forms.LoadStore.LdpOffset.form s ∧ s.regs.PSTATE.BTYPE = 0#2 ∧
        Debug.Off s :=
  fun {_} _ _ => ⟨_, Impl.Forms.LoadStore.LdpOffset.data.encode CT0LdpCard.x0F, CT0LdpCard.x0F,
    stK true, by decide, CT0LdpCard.ldpReadFacts_stK true,
    aluI.toInt.ready (by decide) rfl (aluBase_stK true) see_stK,
    (decodeNoErr_nonvacuous true).2.2.1, off true⟩

end witness

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0HundCard
