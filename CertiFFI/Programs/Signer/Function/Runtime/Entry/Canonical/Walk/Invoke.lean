/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.System
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Resume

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

open S3RebuildCfg
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open KitMem

private theorem carry {u v : State} (walk : Walks u v) (P : State → Prop)
    (step : ∀ {x y}, P x → Step.Hop x y → P y) (h : P u) : P v := by
  induction walk with
  | refl => exact h
  | snoc _ hop ih => exact step ih hop

variable {s t : State} {C : Context} {p link : VA} {v : BitVec 32} {i n : Nat}
  {W region : VA → Prop} {post : State → Prop}

/-- Project a callee's confined run into the outer first-return window.
The same path supplies the caller frame, cycle count and write bound. -/
theorem invoke (cur : Cursor C.code s p v) (lr : s.regs.gpr[30] = link)
    (atLink : link = C.pc i) (hi : i < 57) (st : LineCert.WordStatic (word i))
    (out : ¬ region C.ret) (safe : SafeText C W)
    (ls : featureAt (seeReset s).regs .FEAT_LS64 = false)
    (call : Callees.confined C.main n link region (fun _ => W)
      post C.k s) (cont : ∀ z, post z → Callees.Continues W s z) :
    ∃ t, C.Run W n s t ∧ C.At i t ∧ post t ∧ CardReturned link t ∧
      ∃ xs, Segment C.main C.k C.ret (fun _ => W) n s t xs ∧
        ∀ x ∈ xs, ¬ CardReturned link x.pre ∧ region x.pre.regs._PC := by
  obtain ⟨xs,ks,os,t,path,len,returned,each,res,writes⟩ := call
  have back := cont t res
  have frame : OwnWritesView s t (TagClosed W) := by
    intro q hq sep
    simpa only [el0ReadByte_seeReset] using back.frame q hq sep
  have ag : Agree rebuildLocs (seeReset s).regs (seeReset t).regs :=
    fun l hl => back.sys l (List.mem_append_left _ hl)
  have walk : KeepsWalk s t := carry back.walks
  have miss : ∀ x ∈ xs, ¬ CardReturned C.ret x.pre := by
    intro x hx ret
    have inside := (each x hx).2
    rw [ret.2] at inside
    exact out inside
  refine ⟨t,⟨⟨xs,⟨ks,os,path⟩,len,miss,writes⟩,walk,ag,back.extra,back.vectors,frame⟩,
    resume cur (lr.trans atLink) (C.sites i hi st) (returned.2.trans lr.symm)
      back.btype back.quiet ((featureEq (s := s) (t := t) ag .FEAT_LS64).trans ls)
      back.resumes walk ?_,res,returned,xs,⟨⟨ks,os,path⟩,len,miss,writes⟩,each⟩
  exact fun q b h j hj => frame _ (C.textLow q b h j hj) (safe q b h j hj)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
