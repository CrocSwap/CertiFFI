/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Limbs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid6
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid8
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Mem3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.RC.SiteFields
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Bl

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

open Forms.Branch

/-- The three BL sites are checked once against the words of the caller.
The immediate is resolved relative to the symbolic load base. -/
structure DirectCall (i : Nat) (off : VA) (x : BitVec 26) : Prop where
  index : i < 57
  hw : Continues (word i)
  cf : classifyForm (word i) = some BL.form
  enc : BL.encode x = word i
  nr : CardNoRetry.NonRaiserWord (word i) = true
  target : isCanonicalOff + BitVec.ofNat 64 (4 * i) +
    sign_extend (x ++ 0#2) 64 = off

theorem allocCall : DirectCall 25 allocOff x25 :=
  ⟨by decide,⟨hav_25,by decide⟩,by decide +kernel,enc_25,by decide +kernel,by decide +kernel⟩

theorem compareCall : DirectCall 35 ltbOff x35 :=
  ⟨by decide,⟨hav_35,by decide⟩,by decide +kernel,enc_35,by decide +kernel,by decide +kernel⟩

theorem freeCall : DirectCall 41 freeOff RC.x41 :=
  ⟨by decide,⟨hav_41,by decide⟩,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

variable {C : Context} {s : State} {i : Nat} {off b : VA} {x : BitVec 26} {v : BitVec 32}

theorem DirectCall.enter (call : DirectCall i off x) (cur : C.At i s)
    (base : C.base = b + isCanonicalOff) (lo : (b + off).toNat < 2^55)
    (site : C.code (b + off) v) :
    ∃ t, C.Read 1 s t ∧ Cursor C.code t (b + off) v ∧
      t.regs.gpr = s.regs.gpr.set 30 (C.pc (i+1)) ∧ t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      t.regs.«__ThisInstrEnc» = .__A64 := by
  have dest : BL.target x s.regs = b + off := by
    rw [BL.target,cur.ready.atPC,Context.pc,base,BitVec.add_assoc b,BitVec.add_assoc b,
      call.target]
  have guard : BlGuard s (word i) x :=
    ⟨call.cf,call.enc,call.nr,(cur.guard call.hw call.nr).av,cur.bt,cur.sep,by rwa [dest]⟩
  obtain ⟨t,_,_,r⟩ := bl cur.ready guard
  obtain ⟨run,next⟩ := Chunk.advance (main := C.main) (k := C.k) (W := fun _ => False)
    cur (C.miss call.index) call.hw r.cycle r.extra r.vec (r.pc.trans dest)
    ((lowBit lo).trans (C.lowPC call.index).symm) site
    (fun q w h j hj => ⟨C.textLow q w h j hj,fun ⟨_,bad,_⟩ => bad⟩)
    (fun q _ _ => (r.frame q).trans (el0ReadByte_seeReset _ _))
  obtain ⟨_,_,_,start⟩ := cur.ready.start
  exact ⟨t,run,next,by rw [r.gpr,cur.ready.atPC,C.next],r.sp,
    TwoRunCycleKeep.enc_a64 start guard.av r.cycle⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
