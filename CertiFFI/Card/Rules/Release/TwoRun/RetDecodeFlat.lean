/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RetDecodeRun
public import IsaWitness.Release.Export.TwoRunReturn
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
public import IsaWitness.ModelIface.Step.Export.RetTargetKeep

/-!
# `Release.TwoRun.RetDecodeFlat`: a normal return of `RET`'s decode is a `RetFrame` step

`ret_decode_run_flat`: from the premises of `ret_decode_run`, every normal return `t` of
`RET Xn`'s decode satisfies `RetFrame s t`: same memory, `StepReady`, and registers changed only on
`retFp` (`SEE`, `BTypeNext`, `Branchtypetaken`, `_PC`, `__BranchTaken`, `CycleAmbient`). It is
`ret_decode_run`'s nested form flattened (restore composition over the pairwise-disjoint `retFp`)
plus `StepReady` of `t` (`RetTargetKeep.stepReady_pcWrite`; readiness reads registers only).
Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady btiFault featureAt Footprint CycleAmbient Loc)
open IsaWitness.Std.UserView (StepReady)
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
set_option autoImplicit false

theorem retFp_pairwise : retFp.Pairwise IsaWitness.Std.Exception.Disj := by
  unfold IsaWitness.Std.Exception.Disj retFp CycleAmbient; decide

private theorem btn_frames (r : Regs) :
    Footprint.restore [.field .BTypeNext] r (Register.BTypeNext.set 0#2 r) = r := by
  cases r; rfl

private theorem btt_frames (r : Regs) :
    Footprint.restore [.field .Branchtypetaken] r
      (Register.Branchtypetaken.set .BranchType_RET r) = r := by
  cases r; rfl

private theorem tgt_frames (a : BitVec 64) (r : Regs) :
    Footprint.restore [.field ._PC, .field .__BranchTaken] r
      (CertiFFI.Card.Rules.Release.Export.SvebM1b.retWrite a r) = r := by
  cases r; rfl

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]

private theorem mono {A : Footprint} (h : A ⊆ retFp) {a b : Regs}
    (e : Footprint.restore A a b = a) : Footprint.restore retFp a b = a :=
  RestoreComposeMono.Facts.restore_frame_mono
    h e

private theorem trans {a b c : Regs} (h1 : Footprint.restore retFp a b = a)
    (h2 : Footprint.restore retFp b c = b) : Footprint.restore retFp a c = a :=
  RestoreComposeMono.Facts.restore_trans
    retFp_pairwise a b c h1 h2

/-- `retRegs (SEE.set see r)` changes only `retFp`. -/
theorem retRegs_flat (see : Int) (r : Regs) :
    Footprint.restore retFp r
      (CertiFFI.Card.Rules.Release.Export.SvebM1b.retRegs (Register.SEE.set see r)) = r :=
  trans (mono (by decide) (CertiFFI.Card.Rules.Release.Export.CycleKeepsUser.seeSet_restore see r))
    (trans (mono (by decide) (btn_frames _)) (mono (by decide) (btt_frames _)))

/-- **Flat `RET`**: every normal return of `RET Xn`'s decode is a `RetFrame` step. -/
theorem ret_decode_run_flat [IsaWitness.ModelIface.Step.StepFacts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Forms.Branch.RET.Fields) (pc : Int) {s t : State}
    (hu : UserReady Forms.Branch.RET.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs → btiFault s2 = false)
    (hsr : StepReady s) (hg : featureAt s.regs .FEAT_GCS = false)
    (h : (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit) s =
      .ok () t) :
    RetFrame s t := by
  obtain ⟨hm, u, hsu, hamb, ht⟩ := CertiFFI.Card.Rules.Release.TwoRun.ret_decode_run x pc hu hbf hsr hg h
  refine ⟨hm, ?_, ?_⟩
  · exact IsaWitness.Export.RetWriteKeep.stepReady_same_regs (s := { u with regs := _ })
      (by rw [ht]; rfl) (IsaWitness.Export.RetTargetKeep.stepReady_pcWrite u _ hsu)
  · rw [ht]
    exact trans (retRegs_flat _ _) (trans (mono (by decide) hamb) (mono (by decide)
      (tgt_frames _ _)))

end CertiFFI.Card.Rules.Release.TwoRun.RetWord
