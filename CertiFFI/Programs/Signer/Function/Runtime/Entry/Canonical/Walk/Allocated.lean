/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.ReturnAlloc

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

variable {k : LinuxK} {C : Context} {n : Nat} {V W : VA → Prop}

theorem widen (h : C.Run V n s t) (sub : ∀ q, V q → W q) : C.Run W n s t := by
  obtain ⟨xs,path⟩ := h.steps
  refine ⟨⟨xs,path.widen (fun _ _ _ _ => sub)⟩,h.walk,h.agree,h.extra,h.vec,?_⟩
  intro q low out
  apply h.frame q low
  rintro ⟨x,hx,eq⟩
  exact out ⟨x,sub x hx,eq⟩

/-- Preserve the particular path on which the allocator granted the block.
All later writes can now use the full 40-byte span. -/
structure Allocated (xi : XI r e k s) (a : IscRt) (u t : State) : Prop where
  prefixRun : (caller xi).Run (mainArgs r e s).foot 24 s u
  entry : AtAlloc (caller xi) (mainArgs r e s) (Alloc.warmWord 0) u
  call : (caller xi).Run (allocArgs r a u).foot 27 u t
  cur : (caller xi).At 26 t
  post : Callees.allocPost r (allocArgs r a u) k u t
  marked : ∃ m, Marked (caller xi) (Front (caller xi) (args e.a r.base s)) 0 13 s m ∧
    Marked (caller xi) (Saving (caller xi) (mainArgs r e s)) 13 24 m u [13,14,15,16]
  xa : Callees.XA r (SignerFootprint r) (allocArgs r a u) k u
  visits : ∀ Config, Coverage r.main (SignerFootprint r) Config k u (allocArgs r a u).g0[30] →
    Supplied r.main (SignerFootprint r) Config k u t
  granted : ∃ xs, Segment r.main k e.ret (iscWrites r e a) 51 s t xs ∧ gotBlock r a xs

theorem allocate (xi : XI r e k s) (w : Warm a r e s) (alloc : Callees.AllocProgress)
    (pass : passes (args e.a r.base s) = true) : ∃ u t, Allocated xi a u t := by
  obtain ⟨u,pre,marked,entry,xa⟩ := reachAlloc xi w pass
  obtain ⟨t,run,cur,post,vis,ys,b,g⟩ := returnAlloc xi w entry xa alloc
  obtain ⟨xs,p⟩ := pre.steps
  have sp : (mainArgs r e s).sp = e.sp0 := xi.entry.2
  have st := entry.sp.trans (congrArg (· - 64#64) sp)
  refine ⟨u,t,pre,entry,run,cur,post,marked,xa,vis,xs ++ ys,?_,?_⟩
  · have first : Segment r.main k e.ret (iscWrites r e a) 24 s u xs :=
      p.widen (fun _ _ _ _ _ h => stackPermit w sp h)
    exact first.append (b.widen (fun _ _ _ _ _ h => allocPermit st h))
  · obtain ⟨z,hz,ok⟩ := g
    exact ⟨z,List.mem_append_right _ hz,ok⟩

theorem Allocated.run {xi : XI r e k s} {u : State} (h : Allocated xi a u t)
    (w : Warm a r e s) : (caller xi).Run (reserve a e) 51 s t := by
  have sp : (mainArgs r e s).sp = e.sp0 := xi.entry.2
  have st := h.entry.sp.trans (congrArg (· - 64#64) sp)
  exact (widen h.prefixRun (stackHit w sp)).append (widen h.call (fun _ b => allocStores st b))

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
