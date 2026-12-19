/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.RetPrecise
public import CertiFFI.Card.Rules.Release.TwoRun.RetWordInv

/-!
# `Release.TwoRun.RetWordP`: E-ret from RET's instance read set

`retWord_spair` asks `RET.data.reads ⊆ P` and `P ⟂ CycleAmbient`. `_EDSCR` is in both
`RET.data.reads` (through `BtiStep.btiReads`) and `CycleAmbient`, so no `P` meets both premises
and the theorem has no instance. `retWord_spairP` is the same pairing from
`RetPrecise.sret_decode_pair_offP`. It asks only that `Rn` (when `Rn < 31`) and
`Forms.Branch.branchReads` be public, in place of `hRd`.
* `ret_decodeExecute_spair_offSRP`: `ret_decodeExecute_spair_offSR` with `hR` replaced.
* `retWord_spairP`: `retWord_spair` with `hRd` replaced.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
open IsaWitness.Release.Export.FormsStep.BranchGcs
set_option autoImplicit false

variable {I : State → Prop}
variable {er : Event → Event} {real : Type} [SailReal real] [SailReal.Laws real]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]

/-- `ret_decodeExecute_spair_offSR` from RET's instance read set. -/
theorem ret_decodeExecute_spair_offSRP {pub : List Loc} {pubMem : Nat → Prop}
    {I R : State → Prop} {I' : Regs → Prop}
    (hI : ∀ s, I s → ProfOffInv s.regs) (hI' : ∀ s, I s → I' s.regs)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (x : Impl.Forms.Branch.RET.data.Fields)
    (hrn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.Branch.RET.form s)
    (hok : ∀ (pc : Int) s t, UserReady Impl.Forms.Branch.RET.form s → I s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → I t)
    (herr : ∀ (pc : Int) s e t, UserReady Impl.Forms.Branch.RET.form s → I s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → I t)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨⟨pub, pubMem, I'⟩, fun s => I s ∧ R s⟩
      ⟨⟨pub, pubMem, I'⟩, fun s => I s ∧ R s⟩
      ⟨⟨pub, pubMem, I'⟩, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  SPairM.mono (SLab.le_invSwap fun s h => hI s h.1) (SLab.le_invSwap fun s h => hI' s h.1)
    (SLab.le_invSwap hI') (fun _ _ h => h)
    (decodeExecute_spair_of_srule_R Impl.Forms.Branch.RET.data.encode x hpc hready hhalt
      hnoerr fun pc _ _ hu hu' hs =>
        sret_decode_pair_offP IsaWitness.Release.FormsStep.BranchGcs.step_ret_form hf hvl x hrn hbr hspe hpm hamb real pc (hok pc)
          (herr pc) hu hu' hs)

/-- **E-ret**, from RET's instance read set: `retWord_spair` with `hRd` replaced by `hrn`
(`Rn` public) and `hbr` (`branchReads` public). -/
theorem retWord_spairP {P : List Loc} {pubMem : Nat → Prop} {R : State → Prop}
    (x : Impl.Forms.Branch.RET.data.Fields) (hI : RetStepInv I)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1)
    (hf : Loc.field .FeatureImpl ∈ P) (hpc : Loc.field ._PC ∈ P)
    (hvl : ∀ l ∈ P, isVlow l = false)
    (hrn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ P)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ P)
    (hspe : ∀ l ∈ speReads, l ∈ P) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ P)
    (hamb : ∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :
    SPairM er ⟨aluLab P pubMem, fun s => I s ∧ R s⟩ ⟨aluLab P pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab P pubMem, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  have hbf : ∀ s, I s → ∀ s2 : State, s2.regs =
      Register.SEE.set Impl.Forms.Branch.RET.form.seeIndex s.regs → btiFault s2 = false :=
    fun s h => IsaWitness.Release.TwoRun.btiFault_of_btype (hI.prof s h).1.1
  ret_decodeExecute_spair_offSRP (er := er) (real := real)
    (pubMem := pubMem) (R := R) (I' := NoBti) (fun s h => hI.prof s h)
    (fun s h => profInv_noBti (hI.prof s h).1) hf hpc hvl x hrn hbr hspe hpm hamb (RetStepInv.halt hI)
    (fun s h hr => RetStepInv.userReady hI h (hR s hr))
    (fun pc s t hu h hd => hI.keep s t h
      (ret_decode_run_flat x pc hu (hbf s h) (hI.ready s h) (hI.prof s h).1.2 hd))
    (fun pc s e t hu h he => by
      obtain ⟨t', ht⟩ := CertiFFI.Card.Rules.Release.TwoRun.ret_decode_ok_ready x pc hu (hbf s h)
        (hI.ready s h) (hI.prof s h).1.2
      rw [ht] at he; cases he)
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := CertiFFI.Card.Rules.Release.TwoRun.ret_decode_ok_ready x pc
        (RetStepInv.userReady hI h (hR s hr)) (hbf s h) (hI.ready s h) (hI.prof s h).1.2
      rw [ht] at he; cases he)

end CertiFFI.Card.Rules.Release.TwoRun.RetWord
