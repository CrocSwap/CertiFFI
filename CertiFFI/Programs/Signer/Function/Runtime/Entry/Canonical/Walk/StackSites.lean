/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.GotSite
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.MemorySites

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
variable {y f : State}

variable {v : State}

open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
variable {real : Type} [Sail.SailReal real] {p : RunStep} {m a₀ : State}
    {Rel : State → State → Prop} {Stop : State → State → State → exception → State → Prop}
    {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}
    (w : Warm a r e s) (h : SiteInputs (SignerFootprint r) p m a₀ Rel Stop R @okCall)

include w in
private theorem stackSpan {n : Nat} (off : Nat) (fits : off + n ≤ 64)
    (aligned : off % 8 = 0) :
    SpanAt (SignerFootprint r) (e.sp0 - 64#64 + BitVec.ofNat 64 off) n 8 := by
  have whole := warmSpan w (b := e.sp0 - BitVec.ofNat 64 iscDepth) (n := iscDepth)
    (by simp [IscRt.stores])
  apply whole.narrow (8192 + off)
  · unfold iscDepth
    omega
  · rw [BitVec.ofNat_add,← BitVec.add_assoc]
    unfold iscDepth
    bv_omega
  · have al := whole.aligned
    unfold iscDepth at al
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_add] at *
    omega

private theorem stackAl (xi : XI r e k s) : e.sp0.toNat % 16 = 0 ∧
    (e.sp0 - 64#64).toNat % 16 = 0 := by
  have al := xi.entry.1.spAlign
  rw [xi.entry.2] at al
  exact ⟨al,by simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]; omega⟩

include w h

theorem memory15 (row : Saving (caller xi) (mainArgs r e s) 13 p.pre) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 15) := by
  have sp := stackSpan w (n := 16) 0 (by decide) (by decide)
  have base : p.pre.regs.SP_EL0 = e.sp0 := by
    have eq : (mainArgs r e s).sp = e.sp0 := xi.entry.2
    rw [← eq]
    exact row.sp
  memory_site h, sp, _
  · rw [base]
    exact (stackAl xi).1
  · change m.regs.SP_EL0 + (-64#64) = _
    rw [h.sp,base]
    bv_omega

theorem memory16 (row : Saving (caller xi) (mainArgs r e s) 14 p.pre) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 16) := by
  have sp := stackSpan w (n := 8) 16 (by decide) (by decide)
  have base : p.pre.regs.SP_EL0 = e.sp0 - 64#64 := by
    have eq : (mainArgs r e s).sp = e.sp0 := xi.entry.2
    rw [← eq]
    exact row.sp
  memory_site h, sp, _
  · rw [base]
    exact (stackAl xi).2
  · change m.regs.SP_EL0 + 16#64 = _
    rw [h.sp,base]

theorem memory17 (row : Saving (caller xi) (mainArgs r e s) 15 p.pre) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 17) := by
  have sp := stackSpan w (n := 16) 32 (by decide) (by decide)
  have base : p.pre.regs.SP_EL0 = e.sp0 - 64#64 := by
    have eq : (mainArgs r e s).sp = e.sp0 := xi.entry.2
    rw [← eq]
    exact row.sp
  memory_site h, sp, _
  · rw [base]
    exact (stackAl xi).2
  · change m.regs.SP_EL0 + 32#64 = _
    rw [h.sp,base]

theorem memory18 (row : Saving (caller xi) (mainArgs r e s) 16 p.pre) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 18) := by
  have sp := stackSpan w (n := 16) 48 (by decide) (by decide)
  have base : p.pre.regs.SP_EL0 = e.sp0 - 64#64 := by
    have eq : (mainArgs r e s).sp = e.sp0 := xi.entry.2
    rw [← eq]
    exact row.sp
  memory_site h, sp, _
  · rw [base]
    exact (stackAl xi).2
  · change m.regs.SP_EL0 + 48#64 = _
    rw [h.sp,base]

theorem memory48 (row : Leaving (caller xi) (tailArgs r e s v) 3 p.pre) (clean : Unchanged p) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 48) := by
  have sp := stackSpan w (n := 16) 48 (by decide) (by decide)
  have base : p.pre.regs.SP_EL0 = e.sp0 - 64#64 := row.sp
  memory_site h, sp, clean.span sp
  · rw [base]
    exact (stackAl xi).2
  · change m.regs.SP_EL0 + 48#64 = _
    rw [h.sp,base]

theorem memory49 (row : Leaving (caller xi) (tailArgs r e s v) 4 p.pre) (clean : Unchanged p) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 49) := by
  have sp := stackSpan w (n := 8) 16 (by decide) (by decide)
  have base : p.pre.regs.SP_EL0 = e.sp0 - 64#64 := row.sp
  memory_site h, sp, clean.span sp
  · rw [base]
    exact (stackAl xi).2
  · change m.regs.SP_EL0 + 16#64 = _
    rw [h.sp,base]

theorem memory50 (row : Leaving (caller xi) (tailArgs r e s v) 5 p.pre) (clean : Unchanged p) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 50) := by
  have sp := stackSpan w (n := 16) 32 (by decide) (by decide)
  have base : p.pre.regs.SP_EL0 = e.sp0 - 64#64 := row.sp
  memory_site h, sp, clean.span sp
  · rw [base]
    exact (stackAl xi).2
  · change m.regs.SP_EL0 + 32#64 = _
    rw [h.sp,base]

theorem memory51 (row : Leaving (caller xi) (tailArgs r e s v) 6 p.pre) (clean : Unchanged p) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 51) := by
  have sp := stackSpan w (n := 16) 0 (by decide) (by decide)
  have base : p.pre.regs.SP_EL0 = e.sp0 - 64#64 := row.sp
  memory_site h, sp, clean.span sp
  · rw [base]
    exact (stackAl xi).2
  · change m.regs.SP_EL0 = _
    rw [h.sp,base]
    bv_omega

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
