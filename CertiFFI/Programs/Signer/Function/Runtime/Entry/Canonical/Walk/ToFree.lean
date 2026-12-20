/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.ReleaseBranch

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

variable {y : State}
def releaseArgs (r : LaunchRecord) (s : State) : RC.Ent :=
  ⟨s.regs.gpr,s.regs.SP_EL0,userMem s,r.base⟩

theorem Compared.readCount (h : Compared xi a u t z y) (w : Warm a r e s) :
    ReadSite y (releaseArgs r y).blk 4 1#32 := by
  have eq : (releaseArgs r y).blk = a.blk := h.blk
  rw [eq]
  have space := (h.alloc.space w).keep ((h.stores.append (widenRead h.call)).walk)
  have lo := (geometry w w.low.1).block
  have al : a.blk.toNat % 8 = 0 := w.aligned (a.blk,40) (by simp [IscRt.stores])
  have bytes := bytesLow (h.header w)
  change BytesAt _ _ ((40#32 ++ 1#32).setWidth 32) at bytes
  rw [show (40#32 ++ 1#32).setWidth 32 = 1#32 by decide +kernel] at bytes
  refine ⟨bytes,?_,by omega,by omega⟩
  intro j hj
  apply space.nl
  rw [h.alloc.block]
  exact ⟨j,by omega,rfl⟩

structure AtFree (xi : XI r e k s) (a : IscRt) (y f : State) : Prop where
  cur : Cursor (caller xi).code f (r.base + freeOff) (FreeObj.foWord 0)
  obj : f.regs.gpr[0] = a.blk
  lr : f.regs.gpr[30] = (caller xi).pc 42
  high : ∀ i (hi : i < 31), 24 ≤ i → i ≤ 28 → f.regs.gpr[i] = y.regs.gpr[i]
  saved : f.regs.gpr[20] = y.regs.gpr[0]
  sp : f.regs.SP_EL0 = y.regs.SP_EL0
  enc : f.regs.«__ThisInstrEnc» = .__A64

theorem toFree (h : Compared xi a u t z y) (w : Warm a r e s) :
    ∃ f, (caller xi).Read 6 y f ∧
      Marked (caller xi) (Releasing (caller xi) (releaseArgs r y)) 0 6 y f ∧ AtFree xi a y f := by
  have beginRC : Releasing (caller xi) (releaseArgs r y) 0 y := ⟨h.cur,rfl,rfl⟩
  obtain ⟨_,p36,c1⟩ := count36 beginRC (h.readCount w)
  obtain ⟨_,p37,c2⟩ := result37 c1
  obtain ⟨_,p38,c3,zero⟩ := dec38 c2
  obtain ⟨_,p39,c4⟩ := fall39 c3 zero
  obtain ⟨_,p40,c5⟩ := block40 c4
  have lo := offsetLow xi.image (off := freeOff) (by decide)
  have target : (caller xi).code (r.base + freeOff) (FreeObj.foWord 0) := .inr (.inr (.inr ⟨rfl,rfl⟩))
  obtain ⟨f,p41,cur,g,sp,enc⟩ := freeCall.enter (C := caller xi) (b := r.base) c5.cur rfl
    (by omega) target
  refine ⟨f,((((p36.append p37).append p38).append p39).append p40).append p41,
    Marked.one (I := Releasing (caller xi) (releaseArgs r y)) (i := 0) p36 beginRC
      |>.push p37 c1 |>.push p38 c2 |>.push p39 c3 |>.push p40 c4 |>.push p41 c5,
    cur,?_,?_,?_,?_,sp.trans c5.sp,enc⟩
  case' refine_3 =>
    intro i hi lo up
    have which : i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
    rcases which with rfl|rfl|rfl|rfl|rfl
  all_goals simp [g,c5.g,RC.Ent.gAt,RC.Ent.stepG,RC.Ent.blk,releaseArgs,h.blk]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
