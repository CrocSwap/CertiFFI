/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.SBridge
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Release.Export.TwoRunMemPolicy
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.FormsStepDataProcImm

/-!
# [X] `Release.Export.TwoRunAluImm`: `SLab` rules for `AddSubImm`/`MoveWide`/`Adr` (D1760 B1-WS1)

Full Grades single-step contracts (`TwoRunStepFullP`) carrying an arbitrary ClaimCard state
invariant `cardInv` (implying `NoBti ∧ sinv`) for 9 immediate and PC-relative ALU forms:
* `AddSubImm` (`ADD`, `ADDS`, `SUB`, `SUBS` immediate): taint-dropping (`*_twoRunFull`) and
  public-preserving (`*_twoRunFull_pub` when source `Rn`/`SP_EL0` is in `pub`).
* `MoveWide` (`MOVZ`, `MOVK`, `MOVN`): taint-dropping (`*_twoRunFull`) and public-preserving
  (`*_twoRunFull_pub` for constant loads `MOVZ`/`MOVN`, and `MOVK` when `Rd ∈ pub`).
* `AddressRelative` (`ADR`, `ADRP`): taint-dropping (`*_twoRunFull`) and public-preserving
  (`*_twoRunFull_pub` since `_PC ∈ pub`).

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunAluImm
open CertiFFI.Card.Rules.Release.TwoRun (twoRunStepFullP_of_spair_cardInv sReadyPub_of_readyPub)
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStepDataProcImm
set_option autoImplicit false

private theorem pc_pub_xFp_gen {pub : List Loc} {pubMem : Nat → Prop}
    (hpc : Loc.field ._PC ∈ pub) (Rd : BitVec 5) :
    Loc.field ._PC ∈ ((aluLab pub pubMem).drop (Impl.LdstKit.xFp Rd)).pub := by
  simp only [aluLab, Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  exact ⟨hpc, fun w hw => xFp_misses (fun _ e => by cases e) w hw⟩

private theorem pc_pub_resFp {pub : List Loc} {pubMem : Nat → Prop}
    (hpc : Loc.field ._PC ∈ pub) (S : Bool) (x : Impl.Forms.AddSubImm.Fields) :
    Loc.field ._PC ∈ ((aluLab pub pubMem).drop (Impl.Forms.AddSubImm.resultFootprint S x)).pub := by
  simp only [aluLab, Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  exact ⟨hpc, fun w hw => resultFootprint_misses_pc S x w hw⟩

variable {pub : List Loc} {pubMem : Nat → Prop} {sinv cardInv : State → Prop}
  (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
  (hocc : SInvOccIndep sinv)
  (hcard : ∀ s, cardInv s → NoBti s.regs ∧ sinv s)
  (real : Type) [SailReal real] (pc : Int)
include hf hpc hocc hcard

/-! ## `AddSubImm` (`ADD`, `ADDS`, `SUB`, `SUBS`) -/

theorem addImm_twoRunFull (x : Impl.Forms.AddSubImm.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubImm.Add.form.seeIndex s.regs })
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubImm.writeResult false false x s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddSubImm.Add.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Add.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubImm.Add.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddSubImm.Add.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Add.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem
      ((aluLab pub pubMem).drop (Impl.Forms.AddSubImm.resultFootprint false x)).pub pubMem
      cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop
      (Impl.Forms.AddSubImm.resultFootprint false x))
    hcard hcard_step (pc_pub_resFp hpc false x) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => saddImm_decode_pair step_add_data hf hocc hsinvSee real x hsinvW
      pc hu hu' hs)

theorem addImm_twoRunFull_pub (hvl : ∀ l ∈ pub, isVlow l = false) (x : Impl.Forms.AddSubImm.Fields)
    (hRn : (if h : x.Rn.toNat < 31 then Loc.gpr ⟨x.Rn.toNat, h⟩ else Loc.field .SP_EL0) ∈ pub)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubImm.Add.form.seeIndex s.regs })
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubImm.writeResult false false x s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddSubImm.Add.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Add.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubImm.Add.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddSubImm.Add.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Add.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩) (S' := ⟨aluLab pub pubMem, sinv⟩)
    hcard hcard_step hpc (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => saddImm_decode_pair_pub step_add_data hf hocc hvl hsinvSee real x hRn
      hsinvW pc hu hu' hs)

theorem addsImm_twoRunFull (x : Impl.Forms.AddSubImm.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubImm.Adds.form.seeIndex s.regs })
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubImm.writeResult true false x s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddSubImm.Adds.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Adds.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubImm.Adds.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddSubImm.Adds.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Adds.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem
      ((aluLab pub pubMem).drop (Impl.Forms.AddSubImm.resultFootprint true x)).pub pubMem
      cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop
      (Impl.Forms.AddSubImm.resultFootprint true x))
    hcard hcard_step (pc_pub_resFp hpc true x) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => saddsImm_decode_pair step_adds_data hf hocc hsinvSee real x hsinvW
      pc hu hu' hs)

theorem addsImm_twoRunFull_pub (hvl : ∀ l ∈ pub, isVlow l = false) (x : Impl.Forms.AddSubImm.Fields)
    (hRn : (if h : x.Rn.toNat < 31 then Loc.gpr ⟨x.Rn.toNat, h⟩ else Loc.field .SP_EL0) ∈ pub)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubImm.Adds.form.seeIndex s.regs })
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubImm.writeResult true false x s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddSubImm.Adds.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Adds.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubImm.Adds.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddSubImm.Adds.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Adds.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩) (S' := ⟨aluLab pub pubMem, sinv⟩)
    hcard hcard_step hpc (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => saddsImm_decode_pair_pub step_adds_data hf hocc hvl hsinvSee real x hRn
      hsinvW pc hu hu' hs)

theorem subImm_twoRunFull (x : Impl.Forms.AddSubImm.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubImm.Sub.form.seeIndex s.regs })
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubImm.writeResult false true x s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddSubImm.Sub.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Sub.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubImm.Sub.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddSubImm.Sub.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Sub.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem
      ((aluLab pub pubMem).drop (Impl.Forms.AddSubImm.resultFootprint false x)).pub pubMem
      cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop
      (Impl.Forms.AddSubImm.resultFootprint false x))
    hcard hcard_step (pc_pub_resFp hpc false x) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => ssubImm_decode_pair step_sub_data hf hocc hsinvSee real x hsinvW
      pc hu hu' hs)

theorem subImm_twoRunFull_pub (hvl : ∀ l ∈ pub, isVlow l = false) (x : Impl.Forms.AddSubImm.Fields)
    (hRn : (if h : x.Rn.toNat < 31 then Loc.gpr ⟨x.Rn.toNat, h⟩ else Loc.field .SP_EL0) ∈ pub)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubImm.Sub.form.seeIndex s.regs })
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubImm.writeResult false true x s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddSubImm.Sub.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Sub.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubImm.Sub.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddSubImm.Sub.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Sub.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩) (S' := ⟨aluLab pub pubMem, sinv⟩)
    hcard hcard_step hpc (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => ssubImm_decode_pair_pub step_sub_data hf hocc hvl hsinvSee real x hRn
      hsinvW pc hu hu' hs)

theorem subsImm_twoRunFull (x : Impl.Forms.AddSubImm.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubImm.Subs.form.seeIndex s.regs })
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubImm.writeResult true true x s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddSubImm.Subs.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Subs.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubImm.Subs.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddSubImm.Subs.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Subs.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem
      ((aluLab pub pubMem).drop (Impl.Forms.AddSubImm.resultFootprint true x)).pub pubMem
      cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop
      (Impl.Forms.AddSubImm.resultFootprint true x))
    hcard hcard_step (pc_pub_resFp hpc true x) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => ssubsImm_decode_pair step_subs_data hf hocc hsinvSee real x hsinvW
      pc hu hu' hs)

theorem subsImm_twoRunFull_pub (hvl : ∀ l ∈ pub, isVlow l = false) (x : Impl.Forms.AddSubImm.Fields)
    (hRn : (if h : x.Rn.toNat < 31 then Loc.gpr ⟨x.Rn.toNat, h⟩ else Loc.field .SP_EL0) ∈ pub)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubImm.Subs.form.seeIndex s.regs })
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubImm.writeResult true true x s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddSubImm.Subs.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Subs.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubImm.Subs.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddSubImm.Subs.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddSubImm.Subs.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩) (S' := ⟨aluLab pub pubMem, sinv⟩)
    hcard hcard_step hpc (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => ssubsImm_decode_pair_pub step_subs_data hf hocc hvl hsinvSee real x hRn
      hsinvW pc hu hu' hs)

/-! ## `MoveWide` (`MOVZ`, `MOVK`, `MOVN`) -/

theorem movz_twoRunFull (x : Impl.Forms.MoveWide.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.MoveWide.Movz.form.seeIndex s.regs })
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.MoveWide.Movz.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movz.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.MoveWide.Movz.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.MoveWide.Movz.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movz.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp_gen hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => smovz_decode_pair step_movz_data hf hocc hsinvSee real x hsinvX
      pc hu hu' hs)

theorem movz_twoRunFull_pub (hvl : ∀ l ∈ pub, isVlow l = false) (x : Impl.Forms.MoveWide.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.MoveWide.Movz.form.seeIndex s.regs })
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.MoveWide.Movz.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movz.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.MoveWide.Movz.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.MoveWide.Movz.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movz.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩) (S' := ⟨aluLab pub pubMem, sinv⟩)
    hcard hcard_step hpc (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => smovz_decode_pair_pub step_movz_data hf hocc hvl hsinvSee real x hsinvX
      pc hu hu' hs)

theorem movk_twoRunFull (x : Impl.Forms.MoveWide.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.MoveWide.Movk.form.seeIndex s.regs })
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.MoveWide.Movk.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movk.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.MoveWide.Movk.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.MoveWide.Movk.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movk.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp_gen hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => smovk_decode_pair step_movk_data hf hocc hsinvSee real x hsinvX
      pc hu hu' hs)

theorem movk_twoRunFull_pub (hvl : ∀ l ∈ pub, isVlow l = false) (x : Impl.Forms.MoveWide.Fields)
    (hRd : ∀ h : x.Rd.toNat < 31, Loc.gpr ⟨x.Rd.toNat, h⟩ ∈ pub)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.MoveWide.Movk.form.seeIndex s.regs })
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.MoveWide.Movk.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movk.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.MoveWide.Movk.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.MoveWide.Movk.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movk.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩) (S' := ⟨aluLab pub pubMem, sinv⟩)
    hcard hcard_step hpc (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => smovk_decode_pair_pub step_movk_data hf hocc hvl hsinvSee real x hRd
      hsinvX pc hu hu' hs)

theorem movn_twoRunFull (x : Impl.Forms.MoveWide.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.MoveWide.Movn.form.seeIndex s.regs })
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.MoveWide.Movn.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movn.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.MoveWide.Movn.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.MoveWide.Movn.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movn.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp_gen hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => smovn_decode_pair step_movn_data hf hocc hsinvSee real x hsinvX
      pc hu hu' hs)

theorem movn_twoRunFull_pub (hvl : ∀ l ∈ pub, isVlow l = false) (x : Impl.Forms.MoveWide.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.MoveWide.Movn.form.seeIndex s.regs })
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.MoveWide.Movn.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movn.data.encode x) : SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.MoveWide.Movn.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.MoveWide.Movn.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.MoveWide.Movn.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩) (S' := ⟨aluLab pub pubMem, sinv⟩)
    hcard hcard_step hpc (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => smovn_decode_pair_pub step_movn_data hf hocc hvl hsinvSee real x hsinvX
      pc hu hu' hs)

/-! ## `AddressRelative` (`ADR`, `ADRP`) -/

theorem adr_twoRunFull (x : Impl.Forms.AddressRelative.Adr.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs :=
        Register.SEE.set Impl.Forms.AddressRelative.Adr.form.seeIndex s.regs })
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddressRelative.Adr.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddressRelative.Adr.data.encode x) :
        SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddressRelative.Adr.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddressRelative.Adr.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddressRelative.Adr.data.encode x) :
        SailM Unit) s =
          .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp_gen hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => sadr_decode_pair step_adr_data hf hocc hsinvSee real x hsinvX
      pc hu hu' hs)

theorem adr_twoRunFull_pub (hvl : ∀ l ∈ pub, isVlow l = false)
    (x : Impl.Forms.AddressRelative.Adr.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs :=
        Register.SEE.set Impl.Forms.AddressRelative.Adr.form.seeIndex s.regs })
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddressRelative.Adr.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddressRelative.Adr.data.encode x) :
        SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddressRelative.Adr.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddressRelative.Adr.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddressRelative.Adr.data.encode x) :
        SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩) (S' := ⟨aluLab pub pubMem, sinv⟩)
    hcard hcard_step hpc (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => sadr_decode_pair_pub step_adr_data hf hpc hocc hvl hsinvSee real x
      hsinvX pc hu hu' hs)

theorem adrp_twoRunFull (x : Impl.Forms.AddressRelative.Adrp.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs :=
        Register.SEE.set Impl.Forms.AddressRelative.Adrp.form.seeIndex s.regs })
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddressRelative.Adrp.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddressRelative.Adrp.data.encode x) :
        SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddressRelative.Adrp.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddressRelative.Adrp.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddressRelative.Adrp.data.encode x) :
        SailM Unit) s =
          .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rd)).pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd))
    hcard hcard_step (pc_pub_xFp_gen hpc _) (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => sadrp_decode_pair step_adrp_data hf hocc hsinvSee real x hsinvX
      pc hu hu' hs)

theorem adrp_twoRunFull_pub (hvl : ∀ l ∈ pub, isVlow l = false)
    (x : Impl.Forms.AddressRelative.Adrp.Fields)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs :=
        Register.SEE.set Impl.Forms.AddressRelative.Adrp.form.seeIndex s.regs })
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.AddressRelative.Adrp.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddressRelative.Adrp.data.encode x) :
        SailM Unit) s =
        .ok () t → cardInv t)
    (hready : ReadyPub pub (UserReady Impl.Forms.AddressRelative.Adrp.form)) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.AddressRelative.Adrp.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.AddressRelative.Adrp.data.encode x) :
        SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem cardInv :=
  twoRunStepFullP_of_spair_cardInv (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩) (S' := ⟨aluLab pub pubMem, sinv⟩)
    hcard hcard_step hpc (sReadyPub_of_readyPub hready)
    (fun _ _ hu hu' hs => sadrp_decode_pair_pub step_adrp_data hf hpc hocc hvl hsinvSee real x
      hsinvX pc hu hu' hs)

end CertiFFI.Card.Rules.Release.Export.TwoRunAluImm
