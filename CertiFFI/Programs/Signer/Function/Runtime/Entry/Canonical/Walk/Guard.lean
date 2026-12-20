/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Prefix
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.LogicalImm
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Direct
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Ret
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static3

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

open KitL1
open IsaWitness.Forms.Impl.Forms.LogicalImm
variable {C : Context} {s : State} {e : Ent}

private theorem bitZ (x : VA) :
    (Sail.BitVec.extractLsb (flags x) 2 2 == 1#1) = (x == 0#64) := by
  have extract (a b : BitVec 1) : Sail.BitVec.extractLsb (a ++ b ++ 0#2) 2 2 = b := by
    revert a b
    decide
  have zero (a : BitVec 1) (b : Bool) :
      (Sail.BitVec.extractLsb (a ++ (if b then 1#1 else 0#1) ++ 0#2) 2 2 == 1#1) = b := by
    rw [extract]
    cases b <;> rfl
  exact zero (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access x 63])) (x == 0#64)

def passes (e : Ent) : Bool := (e.oAll &&& 0xffffffff00000000#64) == 0#64

set_option maxHeartbeats 320000 in
theorem test11 (h : Front C e 11 s) :
    ∃ t, C.Read 1 s t ∧ Front C e 12 t ∧ (t.regs.PSTATE.Z == 1#1) = passes e := by
  have hw : Continues (word 11) := ⟨hav_11,by decide⟩
  obtain ⟨t,_,_,r⟩ := andsImm h.cur.ready (h.cur.guard hw (by decide +kernel)) x11
    (by decide +kernel) enc_11 (by decide +kernel) (by decide) (by decide +kernel)
  obtain ⟨run,cur⟩ := Context.readStep h.cur (by decide) (show 12 < 57 by decide)
    hw static_12 r.cycle r.extra r.vec (by rw [r.out.1,h.cur.ready.atPC,C.next])
    (fun q _ => r.frame q)
  refine ⟨t,run,⟨cur,?_,r.out.2.2.2.1.trans h.sp⟩,?_⟩
  · have discard (g : Vector VA 31) (v : VA) : g.setIfInBounds 31 v = g := by
      simp [Vector.setIfInBounds,Array.setIfInBounds]
    rw [r.out.2.1,h.g,show x11.Rd.toNat = 31 by rfl,discard]
    rfl
  · rw [r.out.2.2.1.2.1, gprVec_projRegs,h.g]
    have val (g : Vector VA 31) :
        logicalImmG .LogicalOp_AND x11.Rn ((masks x11).get (by decide +kernel)).1 g =
          g[16] &&& 0xffffffff00000000#64 := by
      have mask : ((masks x11).get (by decide +kernel)).1 = BitVec.ofNat (width x11) 0xffffffff00000000 := by decide +kernel
      rw [mask]
      rfl
    rw [val,e.g11_16]
    exact bitZ (e.oAll &&& 0xffffffff00000000#64)

theorem branch12 (h : Front C e 12 s) (z : (s.regs.PSTATE.Z == 1#1) = passes e) :
    ∃ t, C.Read 1 s t ∧ t.regs.gpr = e.gAt 13 ∧ t.regs.SP_EL0 = e.sp ∧
      C.At (if passes e then 15 else 13) t := by
  have target : Forms.Branch.Cond.target x12.imm19 s.regs = C.pc 15 := by
    change s.regs._PC + 12#64 = _
    rw [h.cur.ready.atPC,Context.pc,BitVec.add_assoc]
    rfl
  have hw : Continues (word 12) := ⟨hav_12,by decide⟩
  have guard : BcondGuard s (word 12) x12 :=
    ⟨by decide +kernel,enc_12,by decide +kernel,(h.cur.guard hw (by decide +kernel)).av,
      h.cur.bt,h.cur.sep,by
        rw [target,Context.pc,BitVec.toNat_add,BitVec.toNat_ofNat]
        have := C.low
        omega⟩
  obtain ⟨t,_,_,r⟩ := bcond h.cur.ready guard
  have pos : t.regs._PC = C.pc (if passes e then 15 else 13) := by
    rw [r.pc,target,h.cur.ready.atPC,C.next]
    change (if s.regs.PSTATE.Z == 1#1 then _ else _) = _
    rw [z]
    split <;> rfl
  have site : LineCert.WordStatic (word (if passes e then 15 else 13)) := by
    split
    · exact static_15
    · exact static_13
  obtain ⟨run,cur⟩ := Context.readStep h.cur (by decide) (by split <;> decide)
    hw site r.cycle r.extra r.vec pos (fun q _ => r.frame q)
  exact ⟨t,run,r.gpr.trans h.g,r.sp.trans h.sp,cur⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
