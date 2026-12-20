/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Saved

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Spec.Secp256k1.Words (scalarModulus)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std.UserView.Abi (read64 addr)
variable {k : LinuxK} {xi : XI r e k s} {z u : State}
variable {y f : State}

variable {v : State}

theorem Freed.restores (h : Freed xi a u t z y f v) (w : Warm a r e s) :
    Restores (tailArgs r e s v) v := by
  let m := mainArgs r e s
  have sp : m.sp = e.sp0 := xi.entry.2
  constructor
  · have lo := (geometry w w.low.1).sp
    have align : e.sp0.toNat % 16 = 0 := by rw [← sp]; exact xi.entry.1.spAlign
    change (e.sp0 - 64#64).toNat % 16 = 0
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]; omega
  · have site := h.slot w 0 16 (by decide) (by decide) (by decide)
      (SvebM1b.pair16 m.g0[29] m.g0[30]) (by
        intro j hj
        rw [← sp]
        exact Main.read0 m j hj)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at site
    exact site
  · have site := h.slot w 16 8 (by decide) (by decide) (by decide)
      m.g0[23] (by
        intro j hj
        rw [← sp]
        exact Main.read16 m j hj)
    exact site
  · have site := h.slot w 32 16 (by decide) (by decide) (by decide)
      (SvebM1b.pair16 m.g0[22] m.g0[21]) (by
        intro j hj
        rw [← sp]
        exact Main.read32 m j hj)
    exact site
  · have site := h.slot w 48 16 (by decide) (by decide) (by decide)
      (SvebM1b.pair16 m.g0[20] m.g0[19]) (by
        intro j hj
        rw [← sp]
        exact Main.read48 m j hj)
    exact site

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
