/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.SBridge
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.FormsStepDataProcRegA
public import IsaWitness.Release.Export.FormsStepDataProcImm
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Release.Export.TwoRunMemPolicy

/-!
# [X] `Release.Export.TwoRunAluShift`: state-invariant taint rules for shifted ALU/shift & `RET`

Full Grades single-step contracts (`TwoRunStepFullP`, carrying arbitrary ClaimCard state invariant
`cardInv` implying `NoBti ∧ sinv` or `ProfInv ∧ sinv`) for the 7 register ALU/shift forms
(`ADD`, `SUB`, `AND`, `BIC`, `ORN`, `ORR` shifted-register, `UBFM`/`LSR`) plus `RET`.

For the 7 ALU/shift forms, operands may be secret: only the destination register `Rd` drops from
the output public set (`(aluLab pub pubMem).drop (xFp Rd)`). No memory-read or exception premise
is needed. `RET` keeps the public set and carries `ProfilePair` (OPEN when SPE/BRBE are
implemented).

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data.
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunAluShift
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.Export.FormsStepDataProcRegA
open IsaWitness.Release.Export.FormsStepDataProcImm
open IsaWitness.Release.Export.FormsStep.BranchGcs
set_option autoImplicit false

variable (pub : List Loc) (pubMem : Nat → Prop) (sinv cardInv : State → Prop)
  (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
  (hocc : SInvOccIndep sinv)
  (hcard : ∀ s, cardInv s → NoBti s.regs ∧ sinv s)
  (real : Type) [SailReal real] (pc : Int)
include hf hpc hocc hcard

/-- `ADD` (shifted register): taint-propagating `TwoRunStepFullP` carrying `cardInv`. -/
theorem addShift_twoRunFull (x : Impl.Forms.AddSubShift.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubShift.Add.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddSubShift.Add.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubShift.Add.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubShift.Add.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddSubShift.Add.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddSubShift.Add.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => saddShift_decode_pair step_add_shift_data hf hocc hsinvSee real x
      hsinvX pc hu hu' hs)

/-- `SUB` (shifted register): taint-propagating `TwoRunStepFullP` carrying `cardInv`. -/
theorem subShift_twoRunFull (x : Impl.Forms.AddSubShift.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubShift.Sub.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddSubShift.Sub.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubShift.Sub.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubShift.Sub.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddSubShift.Sub.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddSubShift.Sub.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => ssubShift_decode_pair step_sub_shift_data hf hocc hsinvSee real x
      hsinvX pc hu hu' hs)

/-- `AND` (shifted register): taint-propagating `TwoRunStepFullP` carrying `cardInv`. -/
theorem andShift_twoRunFull (x : Impl.Forms.LogicalShift.And.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.LogicalShift.And.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LogicalShift.And.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.And.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.LogicalShift.And.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LogicalShift.And.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.And.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => sandShift_decode_pair step_and_shift_data hf hocc hsinvSee real x
      hsinvX pc hu hu' hs)

/-- `BIC` (shifted register): taint-propagating `TwoRunStepFullP` carrying `cardInv`. -/
theorem bicShift_twoRunFull (x : Impl.Forms.LogicalShift.Bic.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.LogicalShift.Bic.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LogicalShift.Bic.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.Bic.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.LogicalShift.Bic.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LogicalShift.Bic.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.Bic.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => sbicShift_decode_pair step_bic_shift_data hf hocc hsinvSee real x
      hsinvX pc hu hu' hs)

/-- `ORN` (shifted register): taint-propagating `TwoRunStepFullP` carrying `cardInv`. -/
theorem ornShift_twoRunFull (x : Impl.Forms.LogicalShift.Orn.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.LogicalShift.Orn.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LogicalShift.Orn.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.Orn.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.LogicalShift.Orn.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LogicalShift.Orn.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.Orn.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => sornShift_decode_pair step_orn_shift_data hf hocc hsinvSee real x
      hsinvX pc hu hu' hs)

/-- `ORR` (shifted register): taint-propagating `TwoRunStepFullP` carrying `cardInv`. -/
theorem orrShift_twoRunFull (x : Impl.Forms.LogicalShift.Orr.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.LogicalShift.Orr.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LogicalShift.Orr.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.Orr.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.LogicalShift.Orr.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LogicalShift.Orr.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.Orr.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => sorrShift_decode_pair step_orr_shift_data hf hocc hsinvSee real x
      hsinvX pc hu hu' hs)

/-- `UBFM` (`LSR` immediate): taint-propagating `TwoRunStepFullP` carrying `cardInv`. -/
theorem ubfm_twoRunFull (x : Impl.Forms.MaskImmediate.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.Bitfield.Ubfm.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.Bitfield.Ubfm.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Bitfield.Ubfm.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.Bitfield.Ubfm.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.Bitfield.Ubfm.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.Bitfield.Ubfm.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => subfm_decode_pair step_ubfm_data hf hocc hsinvSee real x
      hsinvX pc hu hu' hs)

end CertiFFI.Card.Rules.Release.Export.TwoRunAluShift

namespace CertiFFI.Card.Rules.Release.Export.TwoRunAluShift
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.Export.FormsStep.BranchGcs
set_option autoImplicit false

/-- `RET` lifted to `SLab` (`TwoRunStepFullP` carrying arbitrary ClaimCard state invariant
`cardInv` implying `ProfInv ∧ sinv`). -/
theorem ret_twoRunFull_sl {pub : List Loc} {pubMem : Nat → Prop} {sinv cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Impl.Forms.Branch.RET.data.reads, l ∈ pub)
    (hprof : ProfilePair gradeEraseValue ⟨pub, pubMem, ProfInv⟩)
    (hcard : ∀ s, cardInv s → ProfInv s.regs ∧ sinv s)
    (real : Type) [SailReal real] (x : Impl.Forms.Branch.RET.data.Fields) (pc : Int)
    (hok : ∀ s t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.Branch.RET.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.Branch.RET.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.Branch.RET.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨{ pub := pub, pubMem := pubMem, inv := ProfInv }, sinv⟩)
    (Se := ⟨{ pub := pub, pubMem := pubMem, inv := ProfInv }, sinv⟩)
    (S' := ⟨{ pub := pub, pubMem := pubMem, inv := ProfInv }, sinv⟩)
    hcard hcard_step hpc (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => sret_decode_pair IsaWitness.Release.FormsStep.BranchGcs.step_ret_form hf hvl hR hprof real x pc hok herr hu hu' hs)

end CertiFFI.Card.Rules.Release.Export.TwoRunAluShift
