/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Sites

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

theorem narrowText {C : Context} {V W : VA → Prop} (h : SafeText C W)
    (sub : ∀ q, V q → W q) : SafeText C V := by
  rintro q b site i hi ⟨y,hy,tag⟩
  exact h q b site i hi ⟨y,sub y hy,tag⟩

abbrev mainArgs (r : LaunchRecord) (e : IscE Scalar) (s : State) :=
  toMain (args e.a r.base s)

theorem reachAlloc {k : LinuxK} (xi : XI r e k s) (w : Warm a r e s)
    (pass : passes (args e.a r.base s) = true) :
    ∃ t, (caller xi).Run (mainArgs r e s).foot 24 s t ∧
      (∃ m, Marked (caller xi) (Front (caller xi) (args e.a r.base s)) 0 13 s m ∧
        Marked (caller xi) (Saving (caller xi) (mainArgs r e s)) 13 24 m t [13,14,15,16]) ∧
      AtAlloc (caller xi) (mainArgs r e s) (Alloc.warmWord 0) t ∧
      Callees.XA r (SignerFootprint r) (allocArgs r a t) k t := by
  have sp : (mainArgs r e s).sp = e.sp0 := xi.entry.2
  have text : TextAt (caller xi) s := textAt xi.entry r.main k (targets r) (targetLow xi.image)
    (targetFetch xi.image) (iscBodyImage xi.image)
  have front := frontOfEntry (C := caller xi) (s := s) (e := e) r.base xi.entry xi.system.1.1 text xi.env.pending xi.quiet.ls64
  have site : (caller xi).code (r.base + allocOff) (Alloc.warmWord 0) :=
    .inr (.inl ⟨rfl,rfl⟩)
  have low := offsetLow xi.image (off := allocOff) (by decide)
  obtain ⟨t,run,marked,atCall⟩ := toAlloc front (inputOfEntry (e := e) (s := s) r.base xi.entry xi.system.1.1)
    (fun q _ => el0ReadByte_seeReset s q) pass
    (narrowText (safeCaller xi w) (stackHit w sp)) (stackSpace xi w sp) rfl
    (show (r.base + allocOff).toNat < 2^55 by omega) site
  exact ⟨t,run,marked,atCall,allocPre (C := caller xi) (m := mainArgs r e s) xi w rfl rfl sp run atCall⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
