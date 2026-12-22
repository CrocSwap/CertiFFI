/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.Memory.Internal.AccDescEL0
public import CertiFFI.Card.Execution.Release.Export.TripleBodyDefs
public import CertiFFI.Card.Execution.Release.Export.TripleLoop
public import CertiFFI.Card.Execution.Release.Export.LaneTripleStartScope
public import IsaWitness.Release.Export.UserSimdStructL5AP5
import IsaWitness.ModelIface.Step.Export.UserZScope
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes IsaWitness.Cycle.Proof.User.Structure CertiFFI.Card.Execution.Proof.Structure
open IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Memory.Triple
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Std.SimdAccess
variable {x : State} {hi0 hi1 : BitVec 64} {see : Int}
theorem carry {p q : Prog} {s t : State} (eq : p.run s = q.run t)
    (h : Aborts hi0 hi1 t q) : Aborts hi0 hi1 s p := by
  obtain ⟨u,r,run,h⟩ := h
  exact ⟨u,r,eq.trans run,h⟩

private theorem bumps_mem (sites : List Nat) (s : State) :
    (BtiStep.bumpsState sites s).mem = s.mem := by
  induction sites generalizing s with
  | nil => rfl
  | cons i _ ih => exact ih (bumpState i s)

private theorem skip_mem (sites : List Nat) (s : State) :
    (skipState sites s).mem = s.mem := by
  induction sites generalizing s with
  | nil => rfl
  | cons i _ ih => exact ih (bumpState i s)

theorem draws (sites : List Nat) {p : Prog} (h : Hit x see hi0 hi1 p) :
    Hit x see hi0 hi1 (BtiStep.bumps sites p) := by
  intro s rs ms
  exact carry (IsaWitness.Std.BtiStep.run_bumps _ _ _)
    (h _ ((IsaWitness.Std.BtiStep.bumpsState_regs _ s).trans rs)
    ((bumps_mem _ s).trans ms))

private theorem hostStep (host : hostAt (entered x see).regs = true)
    {k : Bool → Prog} (h : Hit x see hi0 hi1 (k true)) : Hit x see hi0 hi1 (askHost k) := by
  intro s rs ms
  have eq := IsaWitness.Std.SimdAccess.askHost_run k s
  rw [rs,host] at eq
  exact carry eq (h _ ((IsaWitness.Std.BtiStep.bumpsState_regs _ s).trans rs)
    ((bumps_mem _ s).trans ms))

private theorem el2Step (el : el2At (entered x see).regs = true)
    {k : Bool → Prog} (h : Hit x see hi0 hi1 (k true)) : Hit x see hi0 hi1 (askEL2 k) := by
  intro s rs ms
  have eq := IsaWitness.Std.SimdAccess.askEL2_run k s
  rw [rs,el] at eq
  exact carry eq (h _ ((IsaWitness.Std.BtiStep.bumpsState_regs _ s).trans rs)
    ((bumps_mem _ s).trans ms))

private theorem testStep {c : Regs → Bool} {p q : Prog}
    (h : Hit x see hi0 hi1 (if c (entered x see).regs then p else q)) :
    Hit x see hi0 hi1 (testRegs c p q) := by
  intro s rs ms
  unfold testRegs Aborts
  rw [IsaWitness.Std.Prog.run_test,rs]
  split <;> rename_i he <;> simp only [he, ↓reduceIte] at h <;> exact h s rs ms

theorem adv (ok : Enabled (entered x see).regs) {p : Prog}
    (h : Hit x see hi0 hi1 p) : Hit x see hi0 hi1 (checkAdvSimd p) := by
  unfold checkAdvSimd checkFpen
  apply hostStep ok.host
  simp only [ite_true]
  unfold checkCptr
  apply el2Step ok.el
  unfold afterEL2Query
  simp only [ite_true]
  apply testStep
  rw [ok.uses, ite_eq_left rfl]
  suffices h1 : Hit x see hi0 hi1
      (testRegs el2TrapFpenDisabled (fpTrap EL2) (checkEL3 (checkStreaming p))) from
    fun s rs ms => carry (IsaWitness.Std.Prog.run_bump _ _ _) (h1 (bumpState 2416 s) rs ms)
  apply testStep
  simp only [ok.disabled, Bool.false_eq_true, ↓reduceIte]
  unfold checkEL3
  apply testStep
  simp only [ok.trap, Bool.false_eq_true, ↓reduceIte]
  unfold checkStreaming
  apply testStep
  simpa only [ok.stream, Bool.false_eq_true, ↓reduceIte] using h

theorem descriptor (ready : ExecInv x x) (back : DataMemoryBacked x)
    (m : MemPremises x) (layout : Layout x) (base : (projRegs x).gpr 1 = 0xff0#64)
    (lo0 lo1 : BitVec 64) (old0 : (projRegs x).vlow 0 = hi0 +++ lo0)
    (old1 : (projRegs x).vlow 1 = hi1 +++ lo1)
    (k : AccessDescriptor → BitVec 64 → Prog)
    (loop : ∀ a, ∃ finish, k a 0xff0#64 = IsaWitness.Forms.Impl.LdstKit.transferLoopProg 3 true
      (.lane .double ⟨0,by decide⟩) 0 0xff0#64 a finish) :
    Hit x see hi0 hi1 (IsaWitness.Forms.Impl.Mem.accASIMDProg .MemOp_LOAD false true fun a =>
      IsaWitness.Forms.Impl.LdstKit.baseProg 1#5 (k a)) := by
  intro s rs ms
  obtain ⟨seed,hseed⟩ := Mem.adDraw_pure (nextLabel 769 s) (bumpState 769 s)
  have dr : (Undef.model .AccessDescriptor).run (nextLabel 769 s) (bumpState 769 s) =
      .ok seed (bumpState 769 s) := hseed
  let u :=
    skipState (IsaWitness.Forms.Impl.Mem.accVectorSites (entered x see).regs) (bumpState 769 s)
  let a := IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_LOAD false true seed (entered x see).regs
  have ac : Access x a := accessOfQuery ready back m ⟨.inr rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨by decide,.inr rfl,rfl,rfl,rfl,rfl,.inl rfl,.inl rfl,.inl rfl,
      rfl,rfl,rfl,rfl,rfl,by intro h; cases h⟩
  have ru : u.regs = (entered x see).regs :=
    (IsaWitness.Std.skipState_regs _ (bumpState 769 s)).trans rs
  have e : AtLane x u := ⟨(skip_mem _ (bumpState 769 s)).trans ms,see,x.regs._Z,ru⟩
  have g : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 1#5 (entered x see).regs = 0xff0#64 := base
  have eq : (IsaWitness.Forms.Impl.Mem.accASIMDProg .MemOp_LOAD false true fun a =>
      IsaWitness.Forms.Impl.LdstKit.baseProg 1#5 (k a)).run s = (k a 0xff0#64).run u := by
    simp only [IsaWitness.Forms.Impl.Mem.accASIMDProg, IsaWitness.Std.Prog.run_choose, dr,
      IsaWitness.Std.Prog.run_skip, IsaWitness.Std.Prog.run_peek,
      IsaWitness.Std.skipState_regs, IsaWitness.Forms.Impl.LdstKit.baseProg,
      show ¬ (1#5).toNat = 31 by decide, ite_false,
      show (bumpState 769 s).regs = s.regs from rfl, rs, g]
    rfl
  obtain ⟨finish,he⟩ := loop a
  rw [he] at eq
  exact carry eq (tripleLoop ac e layout lo0 lo1 (by unfold projRegs; rw [ru]; exact old0)
    (by unfold projRegs; rw [ru]; exact old1) finish)

end CertiFFI.Card.Execution.Memory.Triple
