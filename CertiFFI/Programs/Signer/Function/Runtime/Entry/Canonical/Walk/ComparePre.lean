/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Operands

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

theorem comparePre (h : Allocated xi a u t) (w : Warm a r e s)
    (c : AtCompare xi (blockArgs r t) z) (p : (caller xi).Run (reserve a e) 10 t z) :
    (compareSpec r a (mainArgs r e s)).Pre z := by
  have run := (h.run w).append p
  have code := codeAt w xi.image run.walk run.frame (by decide) (by decide) (ltbImage xi.image)
  have sys := comparatorSys c w run code
  obtain ⟨x0,x1,_,lr⟩ := c.live
  have line : ¬ SvebM1b.InLine (r.base + ltbOff) 35 z.regs.gpr[30] := by
    rw [lr]; exact compareLink xi
  have el := c.cur.ready.el
  have bound := xi.entry.1.boundBase
  have al := xi.entry.1.align
  have ret : z.regs.gpr[30] = r.base + isCanonicalOff + 144#64 := lr
  refine ⟨⟨?_,x0.trans h.block,x1,rfl,?_,line,?_,codeView code,rfl,rfl,
    packed h w c,modulus xi.image w run,(geometry w w.low.1).block,objectLow w,
    ?_,c.cur.ready.aligned,?_,?_⟩,sys,?_⟩
  · exact (SvebAbiView.abiView_pc z el).trans c.cur.ready.atPC
  · intro eq
    exact line ⟨0,by decide,by rw [eq];simp;rfl⟩
  · rw [ret,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · change (r.base + ltbOff).toNat + 140 ≤ 2^55
    have cap : ltbOff.toNat + 140 ≤ Facts.load2Vaddr + Facts.load2Memsz := by decide
    have := xi.image.bound
    rw [BitVec.toNat_add]; omega
  · simpa [userSide,OSWitness.Machine.userRegs,el] using c.cur.bt
  · have il : z.regs.PSTATE.IL = 0#1 := sys.run.hnoIllegal
    simpa [userSide,OSWitness.Machine.userRegs,el] using il
  · rw [ret,BitVec.toNat_add,BitVec.toNat_ofNat]; omega

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
