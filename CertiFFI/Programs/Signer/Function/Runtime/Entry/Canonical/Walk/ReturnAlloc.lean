/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Permit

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

variable {k : LinuxK} {u : State}

theorem allocOutside (xi : XI r e k s) :
    ¬ (allocArgs r a u).Region e.ret := by
  rintro ⟨i,hi,eq⟩
  have cap : 4 * Alloc.warmLen ≤ Facts.allocSmallCoreSize := by decide
  exact xi.outside (Seal.addr r Facts.allocSmallCoreOff,Facts.allocSmallCoreSize)
    (by simp [iscCallees]) (4 * i) (by change 4 * i < Facts.allocSmallCoreSize; omega) eq

theorem returnAlloc (xi : XI r e k s) (w : Warm a r e s)
    (entry : AtAlloc (caller xi) (mainArgs r e s) (Alloc.warmWord 0) u)
    (xa : Callees.XA r (SignerFootprint r) (allocArgs r a u) k u)
    (alloc : Callees.AllocProgress) :
    ∃ t, (caller xi).Run (allocArgs r a u).foot 27 u t ∧ (caller xi).At 26 t ∧
      Callees.allocPost r (allocArgs r a u) k u t ∧
      (∀ Config, Coverage r.main (SignerFootprint r) Config k u (allocArgs r a u).g0[30] →
        Supplied r.main (SignerFootprint r) Config k u t) ∧
      ∃ xs, Segment r.main k e.ret (fun _ => (allocArgs r a u).foot) 27 u t xs ∧
        gotBlock r a xs := by
  have sp : u.regs.SP_EL0 = e.sp0 - 64#64 :=
    entry.sp.trans (congrArg (· - 64#64) (show (mainArgs r e s).sp = e.sp0 from xi.entry.2))
  have link : (allocArgs r a u).g0[30] = (caller xi).pc 26 := entry.live.2.1
  have safe : SafeText (caller xi) (allocArgs r a u).foot :=
    narrowText (safeCaller xi w) (fun _ h => allocStores sp h)
  obtain ⟨t,run,cur,res,back,xs,seg,each⟩ :=
    invoke (C := caller xi) (region := (allocArgs r a u).Region)
      entry.cur rfl link (by decide) static_26 (allocOutside xi) safe xa.system.ls64
      (alloc _ _ _ _ _ xa) (fun _ h => h.2.2.1)
  have ne : u.regs._PC ≠ (allocArgs r a u).g0[30] := by
    intro eq
    apply xa.link.2.2.1
    exact ⟨0,by decide,by rw [← eq,xa.entry.pc];simp⟩
  obtain ⟨_,_,path⟩ := seg.path
  have supply := fun Config (cover : Coverage r.main (SignerFootprint r) Config k u
      (allocArgs r a u).g0[30]) => suppliedOfCoverage cover path back (fun p hp => (each p hp).1)
  exact ⟨t,run,cur,res,supply,xs,seg,allocGrant (r := r) (a := a) seg ne link back res.1 each⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
