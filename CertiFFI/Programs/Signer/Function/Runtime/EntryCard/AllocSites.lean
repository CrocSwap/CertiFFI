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
set_option maxHeartbeats 4000000
variable {real : Type} [Sail.SailReal real] {P : VA → Prop} {p : RunStep} {m a₀ : State}
  {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

variable (h : SiteInputs P p m a₀ Rel Stop R @okCall)

namespace Callees
open OSWitness.Contract OSWitness.Linux CertiFFI.Card.Walk
open CertiFFI.Card.Rules.Release.Export
variable {r : LaunchRecord} {k : LinuxK} {s : State}

namespace AllocSite
variable {e : Alloc.Ent} (x : XA r P e k s)
include h x

theorem memory0 (cur : (allocTable e).At s 0 p.pre) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 0) := by
  have sp := x.span (b := e.fp) (n := 16)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, _
  · rw [cur.sp]
    exact x.ok.spAl
  · change m.regs.SP_EL0 + _ = _
    rw [h.sp,cur.sp]
    change e.sp + (-32#64) = e.sp - 32#64
    rw [BitVec.sub_eq_add_neg]

theorem memory1 (cur : (allocTable e).At s 1 p.pre) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 1) := by
  have sp := x.span (b := e.fp + 16#64) (n := 8)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, _
  · rw [cur.sp]
    exact fpAligned x.ok
  · change m.regs.SP_EL0 + _ = _
    rw [h.sp,cur.sp]
    rfl

theorem memory10 (cur : (allocTable e).At s 10 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 10) := by
  have sp := x.span (b := e.tls + 32#64) (n := 16)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[10] + 0#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 10)[10] + 0#64 = _
  rw [x10At10,BitVec.add_zero]

theorem memory13 (cur : (allocTable e).At s 13 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 13) := by
  have sp := x.span (b := e.slot) (n := 8)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[9] + _ = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 13)[9] + _ = _
  rw [x9At13]
  rfl

theorem memory14 (cur : (allocTable e).At s 14 p.pre) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 14) := by
  have sp := x.span (b := e.tls + 32#64) (n := 8)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, _
  change m.regs.gpr[10] + 0#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 14)[10] + 0#64 = _
  rw [x10At14,BitVec.add_zero]

theorem memory15 (cur : (allocTable e).At s 15 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 15) := by
  have sp := x.span (b := e.pg + 8#64) (n := 8)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[9] + 8#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 15)[9] + 8#64 = _
  rw [x9At15]

theorem memory17 (cur : (allocTable e).At s 17 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 17) := by
  have sp := x.span (b := e.blk) (n := 8)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[0] + 0#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 17)[0] + 0#64 = _
  rw [x0At17,BitVec.add_zero]

theorem memory18 (cur : (allocTable e).At s 18 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 18) := by
  have sp := x.span (b := e.pg + 16#64) (n := 4)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  change m.regs.gpr[9] + 16#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 18)[9] + 16#64 = _
  rw [x9At18]

theorem memory19 (cur : (allocTable e).At s 19 p.pre) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 19) := by
  have sp := x.span (b := e.blk) (n := 8)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, _
  change m.regs.gpr[0] + 0#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 19)[0] + 0#64 = _
  rw [x0At19,BitVec.add_zero]

theorem memory20 (cur : (allocTable e).At s 20 p.pre) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 20) := by
  have sp := x.span (b := e.pg + 8#64) (n := 8)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, _
  change m.regs.gpr[9] + 8#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 20)[9] + 8#64 = _
  rw [x9At20]

theorem memory22 (cur : (allocTable e).At s 22 p.pre) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 22) := by
  have sp := x.span (b := e.pg + 16#64) (n := 4)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, _
  change m.regs.gpr[9] + 16#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 22)[9] + 16#64 = _
  rw [x9At22]

theorem memory23 (cur : (allocTable e).At s 23 p.pre) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 23) := by
  have sp := x.span (b := e.blk + 4#64) (n := 2)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, _
  change m.regs.gpr[0] + 4#64 = _
  rw [h.gpr,cur.gpr]
  change (e.gAt 23)[0] + 4#64 = _
  rw [x0At23]

theorem memory24 (cur : (allocTable e).At s 24 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 24) := by
  have sp := x.span (b := e.fp + 16#64) (n := 8)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  · rw [cur.sp]
    exact fpAligned x.ok
  · change m.regs.SP_EL0 + _ = _
    rw [h.sp,cur.sp]
    rfl

theorem memory25 (cur : (allocTable e).At s 25 p.pre)
    (edge : cycleEdge r.main k p .user k) :
    SiteAt real Rel Stop R @okCall m a₀ (Alloc.warmWord 25) := by
  have sp := x.span (b := e.fp) (n := 16)
    (by simp [Alloc.Ent.loads,Alloc.Ent.stores])
  memory_site h, sp, CleanSpan.ofView sp (x.clean cur edge (by decide))
  · rw [cur.sp]
    exact fpAligned x.ok
  · change m.regs.SP_EL0 = _
    rw [h.sp,cur.sp]
    rfl

end AllocSite
end Callees
end CertiFFI.Programs.Signer.Runtime.EntryCard
end
