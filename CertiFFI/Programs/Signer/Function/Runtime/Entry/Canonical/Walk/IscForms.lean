/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Finish
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CalleeCoverage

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

/-- The exact local obligations for the early exit and the warm path.
Each later phase sees the arguments established by the preceding call. -/
structure IscForms (xi : XI r e k s) (a : IscRt) (Config : LinuxK → State → Prop) : Prop where
  reject : passes (args e.a r.base s) = false →
    LocalForms (caller xi) (SignerFootprint r) Config (Front (caller xi) (args e.a r.base s)) 0 15
  guard : passes (args e.a r.base s) = true →
    LocalForms (caller xi) (SignerFootprint r) Config (Front (caller xi) (args e.a r.base s)) 0 13
  save : LocalForms (caller xi) (SignerFootprint r) Config (Saving (caller xi) (mainArgs r e s)) 13 24 [13,14,15,16]
  alloc : ∀ {u}, Callees.XA r (SignerFootprint r) (allocArgs r a u) k u →
    TableForms (Callees.allocTable (allocArgs r a u)) r.main (SignerFootprint r) Config k u
  payload : ∀ {u t}, Allocated xi a u t →
    LocalForms (caller xi) (SignerFootprint r) Config (Building (caller xi) (blockArgs r t)) 0 10 [0,6,8]
  compare : ∀ {u t z y}, Compared xi a u t z y →
    ComparatorForms r.main (SignerFootprint r) Config k z
  release : ∀ {u t z y}, Compared xi a u t z y →
    LocalForms (caller xi) (SignerFootprint r) Config (Releasing (caller xi) (releaseArgs r y)) 0 6
  free : ∀ {f}, Callees.XF r (SignerFootprint r) (freeArgs r a f) k f →
    TableForms (Callees.freeTable (freeArgs r a f)) r.main (SignerFootprint r) Config k f
  restore : ∀ {u t z y f v}, Freed xi a u t z y f v →
    LocalForms (caller xi) (SignerFootprint r) Config (Leaving (caller xi) (tailArgs r e s v)) 0 8

theorem IscForms.coverage {Config : LinuxK → State → Prop} (w : Warm a r e s)
    (forms : IscForms xi a Config) : Coverage r.main (SignerFootprint r) Config k s e.ret := by
  have progress := complete Callees.allocProgress Callees.freeObjProgress r e k s xi a w
  cases pass : passes (args e.a r.base s) with
  | false =>
    have text : TextAt (caller xi) s := textAt xi.entry r.main k (targets r) (targetLow xi.image)
      (targetFetch xi.image) (iscBodyImage xi.image)
    have start := frontOfEntry (C := caller xi) (s := s) (e := e) r.base xi.entry xi.system.1.1
      text xi.env.pending xi.quiet.ls64
    obtain ⟨_,_,marked,back,_⟩ := early start
      (inputOfEntry (e := e) (s := s) r.base xi.entry xi.system.1.1)
      xi.entry.1.x30 xi.entry.1.retLow pass
    exact coverageOfVisits progress (marked.supplied (forms.reject pass)) back
  | true =>
    obtain ⟨u,t,z,y,h⟩ := throughCompare xi w Callees.allocProgress pass
    obtain ⟨f,rc,count,call⟩ := toFree h w
    obtain ⟨v,run,cur,post,visit⟩ := returnFree h w rc call Callees.freeObjProgress
    have freed : Freed xi a u t z y f v := ⟨h,rc,call,run,cur,post⟩
    have start : Leaving (caller xi) (tailArgs r e s v) 0 v := ⟨cur,rfl,freed.stack⟩
    obtain ⟨_,_,tail,back,_⟩ := leave start (freed.restores w)
      (by rw [freed.saved];apply decisionBit) xi.entry.1.x30 xi.entry.1.retLow
    obtain ⟨_,front,save⟩ := h.alloc.marked
    have alloc := h.alloc.visits Config (h.alloc.xa.coverage (forms.alloc h.alloc.xa))
    have pre := xf h w rc call
    have free := visit Config (pre.coverage (forms.free pre))
    have full := (front.supplied (forms.guard pass)).append (save.supplied forms.save)
      |>.append alloc |>.append (h.marked.supplied (forms.payload h.alloc))
      |>.append (h.visits _ _ (forms.compare h)) |>.append (count.supplied (forms.release h))
      |>.append free |>.append (tail.supplied (forms.restore freed))
    exact coverageOfVisits progress full back

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
