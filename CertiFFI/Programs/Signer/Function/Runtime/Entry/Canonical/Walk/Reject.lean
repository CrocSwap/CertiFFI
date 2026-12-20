/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Input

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

open OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Programs.Signer.Spec.Secp256k1
open IsaWitness.Std.UserView

variable {s : State} {e : IscE Scalar} {C : Context}

/-- The entry image is indexed by load address. The two additional
pieces needed for the first fetch are classification and fetch backing. -/
structure TextAt (C : Context) (s : State) : Prop where
  image : ∀ q b, C.code q b → FetchAt s q b

theorem frontOfEntry (b : VA) (entry : iscEntry iscLimbs C.base e (userSide s))
    (sys : EntryS C.base e.pa s) (text : TextAt C s)
    (quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (ls : featureAt (seeReset s).regs .FEAT_LS64 = false) :
    Front C (args e.a b s) 0 s := by
  have p : Platform s := ⟨sys.chip,sys.os,sys.run,sys.cfgScope,sys.emu,sys.user⟩
  have pc : s.regs._PC = C.pc 0 := by
    simp only [Context.pc,Nat.mul_zero,BitVec.add_zero]
    exact (SvebAbiView.abiView_pc s sys.run.el0).symm.trans entry.1.pc
  obtain ⟨ready,sm⟩ := p.ready pc quiet sys.btypeNext ls
    (text.image _ _ (C.sites 0 (by decide) static_0)) sys.cfg0
  have el : s.regs.PSTATE.EL = 0#2 := sys.run.el0
  have bt := entry.1.btype
  simp only [userSide, OSWitness.Machine.userRegs, el] at bt
  exact ⟨⟨ready,sm,by simpa using bt,sys.rdd,text.image⟩,rfl,rfl⟩

theorem resultZero (a : Scalar) (b : VA) (reject : passes (args a b s) = false) :
    iscRes a = 0#8 := by
  have hi : Scalar.isCanonicalSeg0 a.l0.toBitVec a.l1.toBitVec a.l2.toBitVec a.l3.toBitVec
      a.l4.toBitVec a.l5.toBitVec a.l6.toBitVec a.l7.toBitVec &&& 0xffffffff00000000#64 ≠ 0#64 :=
    beq_eq_false_iff_ne.mp reject
  have zero := Scalar.isCanonical_fast _ _ _ _ _ _ _ _ hi
  rw [Scalar.isCanonicalFlow_eq a] at zero
  unfold iscRes
  split at zero <;> simp_all

/-- The rejected input returns at the first visit to the caller's link.
No byte changes, so the same execution works for every write policy. -/
theorem rejectProgress (r : LaunchRecord)
    (entry : iscEntry iscLimbs C.base e (userSide s)) (sys : EntryS C.base e.pa s)
    (text : TextAt C s) (quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (ls : featureAt (seeReset s).regs .FEAT_LS64 = false) (ret : C.ret = e.ret)
    (reject : passes (args e.a r.base s) = false) (W : List RunStep → VA → Prop) :
    progress C.main 15 e.ret W (fun t => t.regs.gpr[0].setWidth 8 = iscRes e.a ∧
      CertiFFI.Card.CardFrame r.os.space (iscFv r e.pa e.sp0) (fun _ => False) iscDepth
        C.k (userSide s) C.k (userSide t)) C.k s := by
  have h := frontOfEntry r.base entry sys text quiet ls
  have lr : (args e.a r.base s).g0[30] = C.ret :=
    (show s.regs.gpr[30] = e.ret from entry.1.x30).trans ret.symm
  obtain ⟨t,run,_,returned,value,regs⟩ :=
    early h (inputOfEntry r.base entry sys) lr (by rw [ret]; exact entry.1.retLow) reject
  obtain ⟨xs,path⟩ := run.steps
  rw [← ret]
  refine (path.widen (V := W) (fun _ _ _ _ _ bad => bad.elim)).finish
    (Nat.le_refl _) returned ⟨?_,regs,?_⟩
  · rw [value,resultZero e.a r.base reject]
    rfl
  · intro v hv _ _
    change (userMem t v <|> C.k.stored v) = (userMem s v <|> C.k.stored v)
    rw [show userMem t v = userMem s v from run.frame v hv.1 (fun ⟨_,bad,_⟩ => bad)]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
