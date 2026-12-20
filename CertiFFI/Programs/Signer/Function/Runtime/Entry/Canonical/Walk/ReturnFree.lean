/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.XF
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static8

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

theorem returnFree (h : Compared xi a u t z y) (w : Warm a r e s)
    (rc : (caller xi).Read 6 y f) (call : AtFree xi a y f)
    (free : Callees.FreeObjProgress) :
    ∃ v, (caller xi).Run (freeArgs r a f).foot 30 f v ∧ (caller xi).At 42 v ∧
      Callees.freePost r (freeArgs r a f) k f v ∧
      ∀ Config, Coverage r.main (SignerFootprint r) Config k f (freeArgs r a f).g0[30] →
        Supplied r.main (SignerFootprint r) Config k f v := by
  have pre := xf h w rc call
  have link : (freeArgs r a f).g0[30] = (caller xi).pc 42 := call.lr
  have safe : SafeText (caller xi) (freeArgs r a f).foot :=
    narrowText (safeCaller xi w) (fun _ hit => freeStores call.obj hit)
  obtain ⟨v,run,cur,res,back,_,seg,each⟩ :=
    invoke (C := caller xi) (region := Callees.freeRegion (freeArgs r a f))
      call.cur rfl link (by decide) static_42 (freeOutside xi) safe pre.system.ls64
      (free _ _ _ _ _ pre) (fun _ h => h.2.1)
  obtain ⟨_,_,path⟩ := seg.path
  exact ⟨v,run,cur,res,fun _ cover =>
    suppliedOfCoverage cover path back (fun p hp => (each p hp).1)⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
