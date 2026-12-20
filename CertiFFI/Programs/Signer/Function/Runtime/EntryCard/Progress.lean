/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComparatorFrame
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitFrame
public import CertiFFI.Programs.Signer.Function.SpecProof.Proofs

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.UserView.Abi (Image)
open IsaWitness.Std (State)
open IsaWitness.Std.Cycle (UserCycle)
open SveV1Closed
set_option autoImplicit false
attribute [local instance] missingSysValid

/-- Convert the comparator run to raw actions. Obtain the frame for each
particular step at its strict prefix, including the final RET. -/
private theorem path {s u z : State} {n j : Nat} {lb pa pb a b c d e f g h : VA} {img : Image}
    (main : Nat) (k : LinuxK)
    (hyp : CalleeSummary.Hyp I0 hI0 Rat Words.invNoLs64
      (Comparator.summary lb img pa pb a b c d e f g h) s)
    (run : RunG (UserCycle Rat Words.invNoLs64) n u z)
    (pre : RunG (UserCycle Rat Words.invNoLs64) j s u)
    (el : u.regs.PSTATE.EL = 0#2) (size : j + n = 35) :
    ∃ xs ks os, OSWitness.Standard.SealStep.PathOf (user main) k u xs ks os k z ∧
      xs.length = n ∧ ∀ st ∈ xs, ¬ CardReturned s.regs.gpr[30] st.pre ∧
        ∀ v : VA, v.getLsbD 55 = false → userMem st.pre v = userMem st.post v := by
  induction run generalizing j with
  | zero => exact ⟨[],[k],[],.nil _ _,rfl,by simp⟩
  | @succ n u t z step _ ih =>
    have lt : j < 35 := by omega
    obtain ⟨pc,line,_⟩ := Comparator.prefix_at hyp lt pre
    have frame := Comparator.frame_step lt line step
    obtain ⟨xs,ks,os,tail,len,each⟩ :=
      ih (LineCert.runG_snoc pre step) step.2.2.2 (by omega)
    let st : RunStep := ⟨main,false,.cycle,u,t⟩
    have one : user main k st .user k :=
      ⟨rfl,rfl,rfl,rfl,rfl,step.1,el,step.2.2.2⟩
    refine ⟨st :: xs,k :: ks,.user :: os,.cons rfl one tail,by rw [List.length_cons,len],?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|mem
    · exact ⟨fun returned => hyp.2.1.1.retLine ⟨j,lt,returned.2.symm.trans pc⟩,
        fun v low => (frame.2.2.2 v low).symm⟩
    · exact each p mem

/-- D2710 (a). One uninterrupted execution from every admitted entry.
All low-half byte observations, including tagged aliases, are unchanged
at every step. The kernel is fixed throughout this execution. -/
theorem lessThanBit : LtbProgress := by
  intro r e k s x
  obtain ⟨a,b,pa,pb,ret⟩ := e
  obtain ⟨env,_,_,_,al,_,entry,sys,_⟩ := x
  have lr : (track s.regs.gpr).x30 = ret := entry.x30
  subst lr
  have pc : s.regs._PC = ltbImg.start r.base :=
    (SvebAbiView.abiView_pc s env.level).symm.trans entry.pc
  have hyp := Comparator.hyp_of_pre (lb := r.base) (img := ltbImg) (pa := pa) (pb := pb)
    (a0 := a.w0.toBitVec) (a1 := a.w1.toBitVec) (a2 := a.w2.toBitVec) (a3 := a.w3.toBitVec)
    (b0 := b.w0.toBitVec) (b1 := b.w1.toBitVec) (b2 := b.w2.toBitVec) (b3 := b.w3.toBitVec)
    ⟨entry,sys,al⟩ pc env.pending
  obtain ⟨t,run⟩ := Comparator.run_exists hyp 35 (Nat.le_refl _)
  obtain ⟨⟨returned,value⟩,_⟩ := Comparator.final_at hyp run
  have frame := Comparator.frame_at hyp (Nat.le_refl _) run
  obtain ⟨xs,ks,os,p,len,each⟩ := path r.main k hyp run (.zero _) env.level rfl
  have el := (SvebM1b.userKept_el frame.1.2.1).trans env.level
  refine ⟨xs,ks,os,t,p,Nat.le_of_eq len,⟨el,returned⟩,fun st mem => (each st mem).1,
    ⟨?_,CertiFFI.Card.cardFrame_leaf (presV1_of_regFrameV1 env.level frame.1) ?_⟩,?_⟩
  · exact value.trans (CertiFFI.Programs.Signer.Spec.Secp256k1.Words.lessThanBitFlow_eq
      a.w0 a.w1 a.w2 a.w3 b.w0 b.w1 b.w2 b.w3)
  · intro v hv
    change (userMem t v <|> k.stored v) = (userMem s v <|> k.stored v)
    rw [show userMem t v = userMem s v from frame.2.2.2 v hv.1]
  · intro left st right split v low changed
    have mem : st ∈ xs := by rw [split]; simp
    exact False.elim (changed ((each st mem).2 v low))

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
