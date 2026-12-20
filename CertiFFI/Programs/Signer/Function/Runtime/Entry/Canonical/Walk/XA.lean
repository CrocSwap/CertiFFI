/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Coverage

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

theorem stackHit {m : Main.Ent} (w : Warm a r e s) (sp : m.sp = e.sp0)
    (q : VA) (h : m.foot q) : reserve a e q := by
  have lo := (geometry w w.low.1).sp
  have pos := stackFoot (m := m) (by rwa [sp]) h
  rw [sp] at pos
  refine ⟨(e.sp0 - 8256#64,8256),by simp [IscRt.stores,iscDepth],
    (q - (e.sp0 - 8256#64)).toNat,?_,?_⟩
  · change _ < 8256
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at pos ⊢
    omega
  · simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [BitVec.add_comm,BitVec.sub_add_cancel]

theorem xa {C : Context} {m : Main.Ent} {v : BitVec 32}
    (xi : XI r e C.k s) (w : Warm a r e s)
    (base : C.base = r.base + isCanonicalOff) (load : m.b = r.base) (sp : m.sp = e.sp0)
    (run : C.Run m.foot 24 s t) (call : AtAlloc C m v t)
    (code : Step.CodeImg (seeReset t) (r.base + Alloc.entryV2) Alloc.warmBytes Alloc.warmImg) :
    Callees.XA r (SignerFootprint r) (allocArgs r a t) C.k t := by
  have st := call.sp.trans (congrArg (· - 64#64) sp)
  refine ⟨envAtCall xi.env call.cur.ready (rseq w ?_),?_,
    systemAtCall xi.system.1.1 xi.quiet run.agree call.cur call.enc,rfl,
    allocOk xi w sp run call,allocLink xi w sp call base,
    allocEntry w load sp xi.system.1.1 run call code⟩
  · intro q hq out
    apply run.frame q hq
    rintro ⟨y,hy,eq⟩
    exact out ⟨y,stackHit w sp y hy,eq⟩
  · rintro q (text|rd|wr)
    · exact textCovered xi (off := Alloc.entryV2) (n := Alloc.warmBytes)
        (by decide) (by decide) text
    · exact (allocLoads st call.live.1 rd).apply w.covered
    · exact (allocStores st wr).left.apply w.covered

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
