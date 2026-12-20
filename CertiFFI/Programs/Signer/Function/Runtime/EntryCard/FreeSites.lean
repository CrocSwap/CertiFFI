/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.MemorySites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CalleeSpan
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CalleeClean

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000


open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
set_option maxHeartbeats 180000
variable {real : Type} [Sail.SailReal real] {P : VA → Prop} {p : RunStep} {m a₀ : State}
  {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

variable (h : SiteInputs P p m a₀ Rel Stop R @okCall)

namespace Callees
open OSWitness.Contract OSWitness.Linux CertiFFI.Card.Walk
open CertiFFI.Card.Rules.Release.Export
variable {r : LaunchRecord} {k : LinuxK} {s : State}

namespace FreeSite
variable {e : FreeObj.Ent} (x : XF r P e k s)
include h x

theorem memory0 (cur : (freeTable e).At s 0 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (FreeObj.words 0) := by
  have sp := x.span (b := e.a + 4#64) (n := 4)
    (by simp [FreeObj.Ent.loads,FreeObj.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[0] + 4#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 0)[0] + 4#64 = _
  rw [x0At0]

theorem memory12 (cur : (freeTable e).At s 12 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (FreeObj.words 12) := by
  have sp := x.span (b := e.b + FreeObj.mapSlot) (n := 8)
    (by simp [FreeObj.Ent.loads,FreeObj.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[8] + _ = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 12)[8] + _ = _
  rw [x8At12]
  rw [BitVec.add_assoc]
  rfl

theorem memory15 (cur : (freeTable e).At s 15 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (FreeObj.words 15) := by
  have sp := x.span (b := e.l1Slot) (n := 8)
    (by simp [FreeObj.Ent.loads,FreeObj.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[8] + IsaWitness.Std.Forms.AddSubExtend.regValue
    ExtendType.ExtendType_UXTX 0 m.regs.gpr[9] = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 15)[8] + IsaWitness.Std.Forms.AddSubExtend.regValue
    ExtendType.ExtendType_UXTX 0 (e.gAt 15)[9] = _
  rw [DecRefV2.uxtx_regValue0,x8At15,x9At15]

theorem memory16 (cur : (freeTable e).At s 16 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (FreeObj.words 16) := by
  have sp := x.span (b := e.l2Slot) (n := 8)
    (by simp [FreeObj.Ent.loads,FreeObj.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[8] + IsaWitness.Std.Forms.AddSubExtend.regValue
    ExtendType.ExtendType_UXTX 3 m.regs.gpr[10] = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 16)[8] + IsaWitness.Std.Forms.AddSubExtend.regValue
    ExtendType.ExtendType_UXTX 3 (e.gAt 16)[10] = _
  rw [DecRefV2.uxtx_regValue3,x8At16,x10At16]

theorem memory18 (cur : (freeTable e).At s 18 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (FreeObj.words 18) := by
  have sp := x.span (b := e.pg) (n := 8)
    (by simp [FreeObj.Ent.loads,FreeObj.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[0] + 0#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 18)[0] + 0#64 = _
  rw [x0At18,BitVec.add_zero]

theorem memory22 (cur : (freeTable e).At s 22 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (FreeObj.words 22) := by
  have sp := x.span (b := e.pg + 24#64) (n := 8)
    (by simp [FreeObj.Ent.loads,FreeObj.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[0] + 24#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 22)[0] + 24#64 = _
  rw [x0At22]

theorem memory23 (cur : (freeTable e).At s 23 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (FreeObj.words 23) := by
  have sp := x.span (b := e.pg + 16#64) (n := 4)
    (by simp [FreeObj.Ent.loads,FreeObj.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[0] + 16#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 23)[0] + 16#64 = _
  rw [x0At23]

theorem memory24 (cur : (freeTable e).At s 24 p.pre) :
    SiteAt real Rel Stop R @okCall m a₀ (FreeObj.words 24) := by
  have sp := x.span (b := e.pg + 24#64) (n := 8)
    (by simp [FreeObj.Ent.loads,FreeObj.Ent.stores])
  memory_site h, sp, _
  change m.regs.gpr[0] + 24#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 24)[0] + 24#64 = _
  rw [x0At24]

theorem memory25 (cur : (freeTable e).At s 25 p.pre) :
    SiteAt real Rel Stop R @okCall m a₀ (FreeObj.words 25) := by
  have sp := x.span (b := e.a) (n := 8)
    (by simp [FreeObj.Ent.loads,FreeObj.Ent.stores])
  memory_site h, sp, _
  change m.regs.gpr[1] + 0#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 25)[1] + 0#64 = _
  rw [x1At25,BitVec.add_zero]

theorem memory27 (cur : (freeTable e).At s 27 p.pre) :
    SiteAt real Rel Stop R @okCall m a₀ (FreeObj.words 27) := by
  have sp := x.span (b := e.pg + 16#64) (n := 4)
    (by simp [FreeObj.Ent.loads,FreeObj.Ent.stores])
  memory_site h, sp, _
  change m.regs.gpr[0] + 16#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 27)[0] + 16#64 = _
  rw [x0At27]

end FreeSite
end Callees
end CertiFFI.Programs.Signer.Runtime.EntryCard
end
