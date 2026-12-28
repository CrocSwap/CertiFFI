/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.VectorMemoryCycle

/-! Register effects common to single and paired vector transfers. -/
open IsaWitness.Release.Export.KitStoreVec (Ok15Agree ok15_branchTakenBit ok15_gpr ok15_pc ok15_speInFlight ok15_userKeptV1)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_see extraKept_trans)
open IsaWitness.Std.Simd (bank exitRun put writeBankRd writeBase writeEnd writeRegs)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open KitStoreVec
open IsaWitness.Forms.Impl.LdstKit (VectorPairAddressing vectorPairExit)
open Sail ArmFull
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def withBase (x : Snap) (wb : Bool) (rn : BitVec 5) (addr : BitVec 64) : Snap :=
  if wb then
    if rn.toNat = 31 then { x with core.sp := addr }
    else { x with core.g := x.core.g.setIfInBounds rn.toNat addr }
  else x

def withLoad (x : Snap) (rt : BitVec 5) {n : Nat} (d : BitVec n) : Snap :=
  { x with v := put x.v rt (d.zeroExtend 128) }

structure TransferRegs (a u : State) (x : Snap) : Prop where
  pc : u.regs._PC = a.regs._PC
  bt : Register.__BranchTaken.get u.regs = Register.__BranchTaken.get a.regs
  ps : u.regs.PSTATE = a.regs.PSTATE
  extra : ExtraKept a.regs u.regs
  idle : Register.SPESampleInFlight.get u.regs = false
  gpr : u.regs.gpr = x.core.g
  sp : u.regs.SP_EL0 = x.core.sp
  vec : bank u = x.v

variable {s₀ s a u t : State} {x : Snap}

theorem TransferSite.start {pc : BitVec 64} {w : BitVec 32} {see : Int}
    (h : TransferSite s₀ x s a u pc w see) : TransferRegs a u x := by
  refine ⟨?_, ?_, ?_, ?_, h.idle, h.gpr, h.sp, h.vec⟩
  all_goals rw [h.regs]
  · rfl
  · rfl
  · rfl
  · exact extraKept_see see _

theorem TransferRegs.same (h : TransferRegs a u x) (e : t.regs = u.regs) :
    TransferRegs a t x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact h.pc
  · rw [e]; exact h.bt
  · rw [e]; exact h.ps
  · rw [e]; exact h.extra
  · rw [e]; exact h.idle
  · rw [e]; exact h.gpr
  · rw [e]; exact h.sp
  · unfold bank; rw [e]; exact h.vec

theorem TransferRegs.store (h : TransferRegs a u x) (ok : Ok15Agree u.regs t.regs)
    (ps : t.regs.PSTATE = u.regs.PSTATE) : TransferRegs a t x := by
  have kept := ok15_userKeptV1 ok ps
  exact ⟨(ok15_pc ok).trans h.pc, (ok15_branchTakenBit ok).trans h.bt, ps.trans h.ps,
    extraKept_trans h.extra kept.2, (ok15_speInFlight ok).trans h.idle,
    (ok15_gpr ok).trans h.gpr, kept.1.1.trans h.sp,
    (show bank t = bank u from funext kept.1.2.2.2.2.2.2).trans h.vec⟩

theorem TransferRegs.load (h : TransferRegs a u x) (rt : BitVec 5) {n : Nat} (d : BitVec n) :
    TransferRegs a (writeEnd rt.toFin d u) (withLoad x rt d) := by
  obtain ⟨_, e⟩ := writeRegs rt.toFin d u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact h.pc
  · rw [e]; exact h.bt
  · rw [e]; exact h.ps
  · rw [e]; exact h.extra
  · rw [e]; exact h.idle
  · rw [e]; exact h.gpr
  · rw [e]; exact h.sp
  · rw [writeBankRd, h.vec]; rfl

theorem TransferRegs.base (h : TransferRegs a u x) (wb : Bool) (rn : BitVec 5)
    (addr : BitVec 64) (e : t.regs = writeBase wb rn addr u.regs) :
    TransferRegs a t (withBase x wb rn addr) := by
  have vec : ∀ v : State, v.regs._Z = u.regs._Z → bank v = x.v := by
    intro v hv
    unfold bank
    rw [hv]
    exact h.vec
  unfold withBase
  unfold writeBase at e
  cases wb
  · exact h.same e
  · by_cases sp : rn.toNat = 31
    · simp only [ite_true, sp] at e ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, vec t (by rw [e])⟩
      · rw [e]; exact h.pc
      · rw [e]; exact h.bt
      · rw [e]; exact h.ps
      · rw [e]; exact h.extra
      · rw [e]; exact h.idle
      · rw [e]; exact h.gpr
      · rw [e]
    · simp only [ite_true, sp, ite_false, IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64] at e ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, vec t (by rw [e])⟩
      · rw [e]; exact h.pc
      · rw [e]; exact h.bt
      · rw [e]; exact h.ps
      · rw [e]; exact h.extra
      · rw [e]; exact h.idle
      · rw [e]; exact congrArg (fun g : Vector (BitVec 64) 31 =>
          g.setIfInBounds rn.toNat addr) h.gpr
      · rw [e]; exact h.sp

theorem TransferRegs.exit (h : TransferRegs a u x) (mode : VectorPairAddressing)
    (rn : BitVec 5) (addr : BitVec 64) :
    ∃ b, (vectorPairExit mode rn addr).run u = .ok () b ∧ b.mem = u.mem ∧
      TransferRegs a b (withBase x mode.writeback rn addr) := by
  obtain ⟨b, run, mem, regs⟩ := exitRun mode rn addr u h.idle
  exact ⟨b, run, mem, h.base _ _ _ regs⟩

theorem TransferRegs.mid {E : Region.Env} (h : TransferRegs a u x)
    (bytes : TransferBytes E s u x) : Mid (fun a b => TransferEnd E s a b x) a u :=
  ⟨h.pc, h.bt, h.ps, h.extra, h.gpr, h.sp, h.vec, bytes⟩

end CertiFFI.Card.Walk.Simd
end
