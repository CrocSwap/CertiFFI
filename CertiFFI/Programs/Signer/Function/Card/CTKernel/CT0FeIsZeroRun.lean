/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0CallTiming
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeIsZeroBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeNormBlocks

/-! Exact execution of the field zero test, including its linked normalization call. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtFeIsZeroBlocks CT0Linked CT0CallTiming
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

structure TraceData where
  start : StateSnap
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64
  d : BitVec 64
  e : BitVec 64
  f : BitVec 64
  g : BitVec 64
  h : BitVec 64
  i : BitVec 64
  j : BitVec 64
  k : BitVec 64
  l : BitVec 64
  fp : BitVec 64
  lr : BitVec 64

namespace TraceData
variable (d : TraceData) (base : BitVec 64)

def before := block0_out base d.start.g d.start.sp d.start.fl d.start.V d.a d.b d.c d.d

def child := linked (pcAt base 8) (d.before base)

def norm :=
  let q := d.child base
  CtFeNormBlocks.block0_out base q.g q.sp q.fl q.V d.e d.f d.g d.h

def out :=
  let q := d.norm base
  block1_out base q.g q.sp none q.V d.i d.j d.k d.l d.fp d.lr

theorem resume : (d.norm base).g[30] = pcAt base 9 := by
  have next : pcAt base 8 + 4#64 = pcAt base 9 := by
    unfold pcAt
    rw [BitVec.add_assoc]
    rfl
  simp [norm, CtFeNormBlocks.block0_out, CtFeNormBlocks.b0_g_25,
    CtFeNormBlocks.b0_g_24,
    CtFeNormBlocks.b0_g_23,
    CtFeNormBlocks.b0_g_21,
    CtFeNormBlocks.b0_g_20,
    CtFeNormBlocks.b0_g_19,
    CtFeNormBlocks.b0_g_18,
    CtFeNormBlocks.b0_g_17,
    CtFeNormBlocks.b0_g_16,
    CtFeNormBlocks.b0_g_15,
    CtFeNormBlocks.b0_g_14,
    CtFeNormBlocks.b0_g_13,
    CtFeNormBlocks.b0_g_12,
    CtFeNormBlocks.b0_g_11,
    CtFeNormBlocks.b0_g_10,
    CtFeNormBlocks.b0_g_9,
    CtFeNormBlocks.b0_g_8,
    CtFeNormBlocks.b0_g_7,
    CtFeNormBlocks.b0_g_6,
    CtFeNormBlocks.b0_g_5,
    CtFeNormBlocks.b0_g_4,
    CtFeNormBlocks.b0_g_3,
    CtFeNormBlocks.b0_g_2,
    CtFeNormBlocks.b0_g_1,
    child, linked, IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands,
    IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands, IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands,
    IsaWitness.Forms.Impl.Forms.AddSubCarry.Adcs.operands, next]

theorem back : (d.out base).g[30] = d.lr := by
  simp [out,block1_out,b1_g_17,b1_g_16,b1_g_15,b1_g_14,b1_g_13,b1_g_12,
    IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands]

structure Valid (E : Env) (a : State) (retPC : BitVec 64) : Prop where
  pre : Block0Ok E a base d.start.g d.start.sp d.start.fl d.start.V d.a d.b d.c d.d
  inner : let q := d.child base
          CtFeNormBlocks.Block0Ok E a base q.g q.sp q.fl q.V d.e d.f d.g d.h
  post : let q := d.norm base
         Block1Ok E a base q.g q.sp none q.V d.i d.j d.k d.l d.fp d.lr
  back : d.lr = retPC

theorem throughNorm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    (code : CodeAt E base) (normCode : CtFeNormBlocks.CodeAt E base)
    (bl : LinkedCall E (pcAt base 8) (CtFeNormBlocks.pcAt base 0))
    {retPC : BitVec 64} {a : State} (ok : d.Valid base E a retPC) :
    Timed 36 E (pcAt base 0) (pcAt base 9) (atSnap a d.start) (atSnap a (returned (d.norm base))) := by
  have first : Timed 8 E (pcAt base 0) (pcAt base 8) (atSnap a d.start) (atSnap a (d.before base)) :=
    block0Timed E good det a base _ _ _ _ _ _ _ _ code ok.pre
  have enter := first.seq (call good det bl a (d.before base))
  have body : Timed 26 E (CtFeNormBlocks.pcAt base 0) (CtFeNormBlocks.pcAt base 26)
      (atSnap a (d.child base)) (atSnap a (d.norm base)) :=
    CtFeNormBlocks.block0Timed E good det a base _ _ _ _ _ _ _ _ normCode ok.inner
  have resume := CT0CallTiming.ret good det a (q := d.norm base)
    (normCode 26 (by decide)) (code.1 9 (by decide)) (d.resume base)
  exact (enter.seq body).seq resume

theorem timed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    (code : CodeAt E base) (normCode : CtFeNormBlocks.CodeAt E base)
    (bl : LinkedCall E (pcAt base 8) (CtFeNormBlocks.pcAt base 0))
    (last : E.code (pcAt base 18) 0xd65f03c0#32)
    {retPC : BitVec 64} {w : BitVec 32} (back : E.code retPC w)
    {a : State} (ok : d.Valid base E a retPC) :
    Timed 46 E (pcAt base 0) retPC (atSnap a d.start) (atSnap a (returned (d.out base))) := by
  have enter := d.throughNorm base good det code normCode bl ok
  have post : Timed 9 E (pcAt base 9) (pcAt base 18) (atSnap a (returned (d.norm base)))
      (atSnap a (d.out base)) :=
    block1Timed E good det a base _ _ _ _ _ _ _ _ _ _ code ok.post
  exact (enter.seq post).seq
    (CT0CallTiming.ret good det a (q := d.out base) last back ((d.back base).trans ok.back))


theorem restored {E : Env} (good : E.Safe) (det : CodeDet E.code)
    (code : CodeAt E base) (normCode : CtFeNormBlocks.CodeAt E base)
    (bl : LinkedCall E (pcAt base 8) (CtFeNormBlocks.pcAt base 0))
    {retPC : BitVec 64} {a s : State} (ok : d.Valid base E a retPC)
    (ha : At E (pcAt base 0) a) (st : atSnap a d.start a)
    (run : RunG (UserCycle Rat fullInventory) 39 a s) :
    s.regs.gpr[30] = retPC := by
  have enter := d.throughNorm base good det code normCode bl ok
  let q := d.norm base
  have post := block1Prefix E good det a base q.g q.sp none q.V d.i d.j d.k d.l d.fp d.lr
    code ok.post 3 (by decide) (by decide)
  obtain ⟨_,_,h⟩ := CT0TimedLeaf.prefixRun det (enter.seq post)
    (code.1 12 (by decide)) ha st run
  have e : s.regs.gpr = b1_g_12 base q.g q.sp none q.V d.i d.j d.k d.l d.fp d.lr := h.2.1
  rw [e]
  simp [b1_g_12,ok.back]

end TraceData
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
