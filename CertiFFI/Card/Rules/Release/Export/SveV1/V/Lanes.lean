/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.StoreLane
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FoldControl
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.Release.Export.SveV1.Step

open IsaWitness.Std.SveV1 (loadLane)
public section
open IsaWitness.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.SimdLength Bytes
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
variable {s u : State} {idx : Int}

private theorem transferStart {v : State}
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (seen : u.regs = Register.SEE.set idx s.regs) (hm : u.mem = s.mem)
    (same : v = {u with choiceOcc := v.choiceOcc}) :
    DataMemoryBacked v ∧ Mem.Store.MemPremises v ∧ ExecInvW [] v v := by
  have hr : v.regs = u.regs := congrArg (·.regs) same
  have hv : v.mem = u.mem := congrArg (·.mem) same
  have ready := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready idx inv.1.1.1
  exact sveWalkFrame ram mem inv (hr.trans seen) (hv.trans hm)
    (IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs (hr.trans seen) ready)

theorem loadSite (x : Ld1bBi.Fields) (vl : Nat) (baseReg : x.rn.toNat ≠ 31)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (seen : u.regs = Register.SEE.set idx s.regs) (hm : u.mem = s.mem) :
    let res := (Ld1bBi.finish x vl).run u
    (∃ t val, res = .ok () t ∧ t.regs = SimdReg.updateZ (Ld1bBi.zt x) val u.regs) ∨
    ∃ t, res = .error (.User (.Error_ExceptionTaken ())) t ∧ Ld1bBi.AbortTrace x vl u t := by
  obtain ⟨v, seed, init, data, same, cut⟩ := Ld1bBi.finishCut x vl u
  rcases cut with run | ⟨rn, _⟩
  case inr => exact (baseReg rn).elim
  obtain ⟨rv, mv, iv⟩ := transferStart ram mem inv seen hm same
  have hr : v.regs = u.regs := congrArg (·.regs) same
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  have h := loadLane (pValue (Ld1bBi.pg x) n u.regs) (Ld1bBi.zt x)
    (Ld1bBi.address x.imm4.toInt n (base x.rn u.regs)) data init
    (x.rn.toNat != 31) seed rv iv mv
  dsimp only at h
  rw [hr] at h
  rcases h with ⟨t, val, ok, effect⟩ | ⟨t, bad, fault⟩
  · exact .inl ⟨t, val, run.trans ok, effect⟩
  · exact .inr ⟨t, run.trans bad, v, seed, data, init, hr, congrArg (·.mem) same, bad, fault⟩

theorem storeSafe (x : St1bBi.Fields) (vl : Nat)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (seen : u.regs = Register.SEE.set idx s.regs) (hm : u.mem = s.mem) :
    let res := (St1bBi.finish x vl).run u
    (∃ t, res = .ok () t ∧ t.regs = u.regs) ∨
    ∃ t, res = .error (.User (.Error_ExceptionTaken ())) t ∧ St1bBi.St1bBiFault x vl u t := by
  obtain ⟨v, seed, same, cut⟩ := St1bBi.finishCut x vl u
  rcases cut with run | ⟨rn, bad, _⟩
  case inr =>
    rw [seen] at bad
    exact Bool.noConfusion ((safe.resolve_left (fun h => h rn)).symm.trans bad)
  have width : St1bBi.width x ∈ [8,16,32,64] :=
    (by decide : ∀ q : BitVec 2,
      Sail.Int.toNatChecked (Int.shiftl 8 q.toNat) ∈ [8,16,32,64]) x.size
  obtain ⟨rv, mv, iv⟩ := transferStart ram mem inv seen hm same
  have hr : v.regs = u.regs := congrArg (·.regs) same
  have h := storeLaneValid (pValue (St1bBi.pg x) _ u.regs) (zValue (St1bBi.zt x) vl u.regs)
    _ width (St1bBi.address x.imm4.toInt (St1bBi.lanes x vl) (base x.rn u.regs))
    (x.rn.toNat != 31) seed rv iv mv
  dsimp only at h
  rw [hr] at h
  rcases h with ⟨t, ok, effect⟩ | ⟨t, bad, active, fault⟩
  · exact .inl ⟨t, run.trans ok, effect⟩
  · exact .inr ⟨t, run.trans bad, active, v, seed, hr, congrArg (·.mem) same,
      congrArg (·.events) same, bad, fault⟩

theorem storeSite (x : St1bBi.Fields) (vl : Nat) (baseReg : x.rn.toNat ≠ 31)
    (width : St1bBi.width x = 8)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (seen : u.regs = Register.SEE.set idx s.regs) (hm : u.mem = s.mem) :
    let res := (St1bBi.finish x vl).run u
    (∃ t, res = .ok () t ∧ t.regs = u.regs) ∨
    ∃ t, res = .error (.User (.Error_ExceptionTaken ())) t ∧ St1bBi.St1bBiFault x vl u t :=
  by
    clear width
    exact storeSafe x vl (.inl baseReg) ram mem inv seen hm

end CertiFFI.Card.Rules.Std.SveV1
