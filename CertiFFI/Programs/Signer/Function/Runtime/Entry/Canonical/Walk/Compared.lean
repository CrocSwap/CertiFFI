/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.CompareRun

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

structure Compared (xi : XI r e k s) (a : IscRt) (u t z y : State) : Prop where
  alloc : Allocated xi a u t
  stores : (caller xi).Run (reserve a e) 10 t z
  marked : Marked (caller xi) (Building (caller xi) (blockArgs r t)) 0 10 t z [0,6,8]
  entry : AtCompare xi (blockArgs r t) z
  call : (caller xi).Read 35 z y
  cur : (caller xi).At 36 y
  post : CalleeSummary.Returns (compareSpec r a (mainArgs r e s)) z y
  visits : ∀ P Config, ComparatorForms r.main P Config k z → Supplied r.main P Config k z y

theorem throughCompare (xi : XI r e k s) (w : Warm a r e s) (alloc : Callees.AllocProgress)
    (pass : passes (args e.a r.base s) = true) :
    ∃ u t z y, Compared xi a u t z y := by
  obtain ⟨u,t,h⟩ := allocate xi w alloc pass
  obtain ⟨z,p,marked,c⟩ := toCompare h w
  obtain ⟨y,q,cur,res,vis⟩ := compareRun h w c p
  exact ⟨u,t,z,y,h,p,marked,c,q,cur,res,vis⟩

variable {y : State}

theorem Compared.run (h : Compared xi a u t z y) (w : Warm a r e s) :
    (caller xi).Run (reserve a e) 96 s y :=
  (((h.alloc.run w).append h.stores).append (widenRead h.call))

theorem Allocated.finish {n : Nat} {post : State → Prop} (h : Allocated xi a u t)
    (p : (caller xi).Run (reserve a e) n t y)
    (len : 51 + n ≤ 140) (back : CardReturned e.ret y) (out : post y) :
    progress r.main 140 e.ret (iscWrites r e a) post k s := by
  obtain ⟨xs,front,grant⟩ := h.granted
  obtain ⟨ys,tail⟩ := p.steps
  exact (front.append (tail.widen (fun _ _ _ _ _ hit => afterGrant grant hit))).finish len back out

theorem Compared.blk (h : Compared xi a u t z y) : y.regs.gpr[19] = a.blk :=
  (h.post.2.2.1.1 19 (by decide) (by decide)).trans
    (h.entry.live.2.2.1.trans h.alloc.block)

theorem Compared.header (h : Compared xi a u t z y) (w : Warm a r e s) :
    BytesAt (userMem y) a.blk (blockArgs r t).hdr := by
  rw [← h.alloc.block]
  have low := (h.alloc.space w).low
  intro j hj
  have lo := lowAdd (n := 40) low j (by omega)
  have v := (h.entry.view.read h.call) _ lo
  rw [el0ReadByte_seeReset] at v
  exact v.trans (SegB.header _ j hj)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
