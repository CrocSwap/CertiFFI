/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.SystemCount
public import CertiFFI.Card.Entry.RecordedLift
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryRecorded
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeBlocks

open IsaWitness.Release.Export.Walk.OpStep (feat_of_rebuildAgree)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeRows
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelope
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeBlocks
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std hiding SysOp
open IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

/-- The listing positions whose updates affect the system snapshot or
execute a speculation barrier. -/
def systemAt : Nat → Option SysOp
  | 2 => some (.readDit 16)
  | 4 => some (.setDit 1)
  | 5 => some (.setSsbs 0)
  | 6 | 38 => some .sb
  | 35 => some (.writeDit 16)
  | 37 => some (.setSsbs 1)
  | _ => none

private theorem check : ∀ j : Fin count, (match systemAt j.val with
    | none => true
    | some op => decide (j.val ∈ blockIndices ∧ j.val + 1 < count ∧
      words j.val = op.word ∧ classifyForm op.word = some op.form)) = true := by
  decide +kernel

variable {L : CtKernelLayout} {a : CtSignArgs} {r : LaunchRecord} {k : LinuxK}
  {entry s₀ s : State} {E : Env} {base : BitVec 64} {v : SysSnap}

/-- Keep the original card entry for replay while stepping from the
actual intermediate state. No ordinary non-raiser hypothesis is needed. -/
theorem systemStep (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    {i : Nat} (hi : i < count) (op : SysOp) (atOp : systemAt i = some op)
    (feat : op.feature s₀) (start : At E (pcAt base i) s) (init : atSysSnap s₀ v s) :
    ∃ t, SysRun E 1 s t ∧ At E (pcAt base (i+1)) t ∧ atSysSnap s₀ (op.after v) t ∧
      VisitRows E r.main k (EntrySite entry L a systemWord) 0 s t := by
  have checked := check ⟨i,hi⟩
  simp only [atOp,decide_eq_true_eq] at checked
  obtain ⟨member,next,word,cf⟩ := checked
  have mem := code.1 i member
  rw [word] at mem
  obtain ⟨_,back⟩ := code.2 _ next
  have advance : pcAt base i + 4#64 = pcAt base (i+1) := by
    simp only [pcAt,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  obtain ⟨t,run,exit,post⟩ := op.counted good det mem back advance cf feat start init
  exact ⟨t,run,exit,post,systemEntryRows (r := r) run start det op mem⟩

open CertiFFI.Card.Entry (Recorded AccessPlan)

theorem terminal {plan : AccessPlan} {align : Nat}
    (good : E.Safe) (det : CodeDet E.code) (mem : E.code (pcAt base 40) (words 40))
    (low : E.ret.toNat < 2^55) (lr : v.g[30] = E.ret)
    (start : At E (pcAt base 40) s) (init : atSysSnap s₀ v s)
    (placed : plan (pcAt base 40) = some (operands 40,align)) :
    ∃ t, Run E 1 s t ∧ t.regs._PC = E.ret ∧ atSysSnap s₀ v t ∧
      Recorded plan E (ctFullScope L a) 1 s t := by
  let plain : StateSnap := ⟨v.g,v.sp,v.fl,v.V⟩
  have lo : plain.g[30].toNat < 2^55 := by change v.g[30].toNat < _; rwa [lr]
  obtain ⟨t,run,done,post,log⟩ := Recorded.stepReturn (P := ctFullScope L a)
    (s₀ := s₀) (v := plain) good det mem lo lr start init.1 placed
  exact ⟨t,run,done,⟨post,run.extra.2.1.trans init.2.1,run.extra.2.2.1.trans init.2.2.1,
    (feat_of_rebuildAgree run.agree).trans init.2.2.2⟩,log⟩

theorem enable (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (dit : featureAt s₀.regs .FEAT_DIT = true)
    (ssbs : featureAt s₀.regs .FEAT_SSBS = true) (sb : featureAt s₀.regs .FEAT_SB = true)
    (start : At E (pcAt base 4) s) (init : atSysSnap s₀ v s) :
    ∃ t, SysRun E 3 s t ∧ At E (pcAt base 7) t ∧
      atSysSnap s₀ {v with dit := 1#1, ssbs := 0#1} t ∧
      VisitRows E r.main k (EntrySite entry L a systemWord) 0 s t := by
  obtain ⟨u,ru,au,hu,x⟩ := systemStep (r := r) (k := k) (entry := entry) (L := L) (a := a)
    (i := 4) good det code (by decide) (.setDit 1) rfl dit start init
  obtain ⟨z,rz,az,hz,y⟩ := systemStep (r := r) (k := k) (entry := entry) (L := L) (a := a)
    (i := 5) good det code (by decide) (.setSsbs 0) rfl ssbs au hu
  obtain ⟨t,rt,atEnd,ht,w⟩ := systemStep (r := r) (k := k) (entry := entry) (L := L) (a := a)
    (i := 6) good det code (by decide) .sb rfl sb az hz
  exact ⟨t,(ru.append rz).append rt,atEnd,ht,(x.append y).append w⟩

theorem restore (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (ssbs : featureAt s₀.regs .FEAT_SSBS = true) (sb : featureAt s₀.regs .FEAT_SB = true)
    (start : At E (pcAt base 37) s) (init : atSysSnap s₀ v s) :
    ∃ t, SysRun E 2 s t ∧ At E (pcAt base 39) t ∧ atSysSnap s₀ {v with ssbs := 1#1} t ∧
      VisitRows E r.main k (EntrySite entry L a systemWord) 0 s t := by
  obtain ⟨u,ru,au,hu,x⟩ := systemStep (r := r) (k := k) (entry := entry) (L := L) (a := a)
    (i := 37) good det code (by decide) (.setSsbs 1) rfl ssbs start init
  obtain ⟨t,rt,atEnd,ht,y⟩ := systemStep (r := r) (k := k) (entry := entry) (L := L) (a := a)
    (i := 38) good det code (by decide) .sb rfl sb au hu
  exact ⟨t,ru.append rt,atEnd,ht,x.append y⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeRows
end
