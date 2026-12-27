/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn

/-! From the list of registers that a return cycle writes to what the state after it keeps. -/

open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Std.SveV1 IsaWitness.Std.Release IsaWitness.Std.Regime
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm agree_of_frames)
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem setBack {K V : Type} [DecidableEq K] (m : RegMap K V) (k : K) (v : V) :
    (m.set k v).set k (m k) = m := by
  funext j; by_cases h : j = k <;> simp [RegMap.set, h]

theorem one {l : Loc} {g : Regs → Regs} (fr : Footprint.Frames [l] g)
    (free : ∀ x ∈ kept, l.overlaps x = false) (r : Regs) : Agree kept r (g r) := fun x hx =>
  agree_of_frames fr (fun w hw => by rw [List.mem_singleton] at hw; subst hw; exact free x hx) r x
    (.head _)

/-- Write `ELR_EL2`. The same function as `Register.ELR_EL2.set`, which is not a card name. -/
def setElr (v : BitVec 64) (r : Regs) : Regs :=
  { r with bank_BitVec_64 := r.bank_BitVec_64.set .ELR_EL2 v }
/-- Write `SP_EL2`. The same function as `Register.SP_EL2.set`, which is not a card name. -/
def setSp (v : BitVec 64) (r : Regs) : Regs := { r with SP_EL2 := v }
theorem w0 (v : BitVec 64) (r : Regs) : Agree kept r (setElr v r) :=
  one (l := .bBitVec_64 .ELR_EL2) (g := setElr v) (by intro r; change { r with bank_BitVec_64 := (r.bank_BitVec_64.set .ELR_EL2 v).set .ELR_EL2 (r.bank_BitVec_64 .ELR_EL2) } = r; rw [setBack]) (by decide +kernel) r
theorem w1 (v : BitVec 64) (r : Regs) : Agree kept r (Register.SPSR_EL2.set v r) :=
  one (l := .bBitVec_64 .SPSR_EL2) (g := Register.SPSR_EL2.set v) (by intro r; change { r with bank_BitVec_64 := (r.bank_BitVec_64.set .SPSR_EL2 v).set .SPSR_EL2 (r.bank_BitVec_64 .SPSR_EL2) } = r; rw [setBack]) (by decide +kernel) r
theorem w2 (v : BitVec 64) (r : Regs) : Agree kept r (setSp v r) :=
  one (l := .field .SP_EL2) (g := setSp v) (by intro r; rfl) (by decide +kernel) r
theorem w3 (v : BitVec 32) (r : Regs) : Agree kept r (Register._EDSCR.set v r) :=
  one (l := .bBitVec_32 ._EDSCR) (g := Register._EDSCR.set v) (by intro r; change { r with bank_BitVec_32 := (r.bank_BitVec_32.set ._EDSCR v).set ._EDSCR (r.bank_BitVec_32 ._EDSCR) } = r; rw [setBack]) (by decide +kernel) r
theorem w4 (v : Bool) (r : Regs) : Agree kept r (Register.__BranchTaken.set v r) :=
  one (l := .field .__BranchTaken) (g := Register.__BranchTaken.set v) (by intro r; rfl) (by decide +kernel) r
theorem w5 (v : BranchType) (r : Regs) : Agree kept r (Register.Branchtypetaken.set v r) :=
  one (l := .field .Branchtypetaken) (g := Register.Branchtypetaken.set v) (by intro r; rfl) (by decide +kernel) r
theorem w6 (v : BitVec 1) (r : Regs) : Agree kept r (Register.EventRegister.set v r) :=
  one (l := .bBitVec_1 .EventRegister) (g := Register.EventRegister.set v) (by intro r; change { r with bank_BitVec_1 := (r.bank_BitVec_1.set .EventRegister v).set .EventRegister (r.bank_BitVec_1 .EventRegister) } = r; rw [setBack]) (by decide +kernel) r
theorem w7 (v : BitVec 32) (r : Regs) : Agree kept r (Register.__ThisInstr.set v r) :=
  one (l := .bBitVec_32 .__ThisInstr) (g := Register.__ThisInstr.set v) (by intro r; change { r with bank_BitVec_32 := (r.bank_BitVec_32.set .__ThisInstr v).set .__ThisInstr (r.bank_BitVec_32 .__ThisInstr) } = r; rw [setBack]) (by decide +kernel) r
theorem w8 (v : __InstrEnc) (r : Regs) : Agree kept r (Register.__ThisInstrEnc.set v r) :=
  one (l := .field .__ThisInstrEnc) (g := Register.__ThisInstrEnc.set v) (by intro r; rfl) (by decide +kernel) r
theorem w9 (v : BitVec 4) (r : Regs) : Agree kept r (Register.__currentCond.set v r) :=
  one (l := .bBitVec_4 .__currentCond) (g := Register.__currentCond.set v) (by intro r; change { r with bank_BitVec_4 := (r.bank_BitVec_4.set .__currentCond v).set .__currentCond (r.bank_BitVec_4 .__currentCond) } = r; rw [setBack]) (by decide +kernel) r
theorem w10 (v : Int) (r : Regs) : Agree kept r (Register.SEE.set v r) :=
  one (l := .bInt .SEE) (g := Register.SEE.set v) (by intro r; change { r with bank_Int := (r.bank_Int.set .SEE v).set .SEE (r.bank_Int .SEE) } = r; rw [setBack]) (by decide +kernel) r
theorem w11 (v : Bool) (r : Regs) : Agree kept r (Register.InGuardedPage.set v r) :=
  one (l := .bBool .InGuardedPage) (g := Register.InGuardedPage.set v) (by intro r; change { r with bank_Bool := (r.bank_Bool.set .InGuardedPage v).set .InGuardedPage (r.bank_Bool .InGuardedPage) } = r; rw [setBack]) (by decide +kernel) r
theorem w12 (v : Bool) (r : Regs) : Agree kept r (Register.__InstructionStep.set v r) :=
  one (l := .bBool .__InstructionStep) (g := Register.__InstructionStep.set v) (by intro r; change { r with bank_Bool := (r.bank_Bool.set .__InstructionStep v).set .__InstructionStep (r.bank_Bool .__InstructionStep) } = r; rw [setBack]) (by decide +kernel) r
theorem w13 (v : Bool) (r : Regs) : Agree kept r (Register.__ExclusiveMonitorSet.set v r) :=
  one (l := .bBool .__ExclusiveMonitorSet) (g := Register.__ExclusiveMonitorSet.set v) (by intro r; change { r with bank_Bool := (r.bank_Bool.set .__ExclusiveMonitorSet v).set .__ExclusiveMonitorSet (r.bank_Bool .__ExclusiveMonitorSet) } = r; rw [setBack]) (by decide +kernel) r
theorem w14 (v : Bool) (r : Regs) : Agree kept r (Register.ShouldAdvanceIT.set v r) :=
  one (l := .field .ShouldAdvanceIT) (g := Register.ShouldAdvanceIT.set v) (by intro r; rfl) (by decide +kernel) r
theorem w15 (v : Bool) (r : Regs) : Agree kept r (Register.ShouldAdvanceSS.set v r) :=
  one (l := .field .ShouldAdvanceSS) (g := Register.ShouldAdvanceSS.set v) (by intro r; rfl) (by decide +kernel) r
theorem w16 (v : BitVec 2) (r : Regs) : Agree kept r (Register.BTypeNext.set v r) :=
  one (l := .field .BTypeNext) (g := Register.BTypeNext.set v) (by intro r; rfl) (by decide +kernel) r

/-- `r` after an ERET cycle that started with these EL2 registers. PSTATE and PC are those of `r`. -/
def written (r : Regs) (elr spsr sp : BitVec 64) (ed : BitVec 32) : Regs :=
  Register.BTypeNext.set 0#2 (Register.ShouldAdvanceSS.set false (Register.ShouldAdvanceIT.set false (Register.__ExclusiveMonitorSet.set false (Register.__InstructionStep.set false (Register.InGuardedPage.set false (Register.SEE.set 203 (Register.__currentCond.set 0xE#4 (Register.__ThisInstrEnc.set .__A64 (Register.__ThisInstr.set IsaWitness.Std.Cycle.eretWord (Register.EventRegister.set 1#1 (Register.Branchtypetaken.set .BranchType_ERET (Register.__BranchTaken.set true (Register._EDSCR.set ed (setSp sp (Register.SPSR_EL2.set spsr (setElr elr r))))))))))))))))

theorem written_agree (r : Regs) (elr spsr sp : BitVec 64) (ed : BitVec 32) :
    Agree kept r (written r elr spsr sp ed) := by
  unfold written
  refine agree_comp ?_ (w16 _ _)
  refine agree_comp ?_ (w15 _ _)
  refine agree_comp ?_ (w14 _ _)
  refine agree_comp ?_ (w13 _ _)
  refine agree_comp ?_ (w12 _ _)
  refine agree_comp ?_ (w11 _ _)
  refine agree_comp ?_ (w10 _ _)
  refine agree_comp ?_ (w9 _ _)
  refine agree_comp ?_ (w8 _ _)
  refine agree_comp ?_ (w7 _ _)
  refine agree_comp ?_ (w6 _ _)
  refine agree_comp ?_ (w5 _ _)
  refine agree_comp ?_ (w4 _ _)
  refine agree_comp ?_ (w3 _ _)
  refine agree_comp ?_ (w2 _ _)
  refine agree_comp ?_ (w1 _ _)
  exact w0 _ _

theorem setSame {K V : Type} [DecidableEq K] (m : RegMap K V) (k : K) (v : V) : m.set k v k = v := by
  simp [RegMap.set]

/-- What a program sees of the registers, and the three hidden values `Returned` reads. -/
structure Sees (r q : Regs) : Prop where
  ps : q.PSTATE = r.PSTATE
  pc : q._PC = r._PC
  sp : q.SP_EL0 = r.SP_EL0
  gpr : q.gpr = r.gpr
  z : q._Z = r._Z
  fc : q.FPCR = r.FPCR
  fs : q.FPSR = r.FPSR
  rw : q.bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0
  ro : q.bank_BitVec_64 .TPIDRRO_EL0 = r.bank_BitVec_64 .TPIDRRO_EL0
  wide : ∀ k, k ≠ .ELR_EL2 → k ≠ .SPSR_EL2 → q.bank_BitVec_64 k = r.bank_BitVec_64 k

theorem Sees.trans {a b c : Regs} (h : Sees a b) (g : Sees b c) : Sees a c :=
  ⟨g.ps.trans h.ps, g.pc.trans h.pc, g.sp.trans h.sp, g.gpr.trans h.gpr, g.z.trans h.z,
    g.fc.trans h.fc, g.fs.trans h.fs, g.rw.trans h.rw, g.ro.trans h.ro,
    fun k x y => (g.wide k x y).trans (h.wide k x y)⟩

theorem s0 (v : BitVec 64) (r : Regs) : Sees r (setElr v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k x _ => by
    change RegMap.set _ _ _ k = _; simp [RegMap.set, x]⟩
theorem s1 (v : BitVec 64) (r : Regs) : Sees r (Register.SPSR_EL2.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k _ x => by
    change RegMap.set _ _ _ k = _; simp [RegMap.set, x]⟩
theorem s2 (v : BitVec 64) (r : Regs) : Sees r (setSp v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s3 (v : BitVec 32) (r : Regs) : Sees r (Register._EDSCR.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s4 (v : Bool) (r : Regs) : Sees r (Register.__BranchTaken.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s5 (v : BranchType) (r : Regs) : Sees r (Register.Branchtypetaken.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s6 (v : BitVec 1) (r : Regs) : Sees r (Register.EventRegister.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s7 (v : BitVec 32) (r : Regs) : Sees r (Register.__ThisInstr.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s8 (v : __InstrEnc) (r : Regs) : Sees r (Register.__ThisInstrEnc.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s9 (v : BitVec 4) (r : Regs) : Sees r (Register.__currentCond.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s10 (v : Int) (r : Regs) : Sees r (Register.SEE.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s11 (v : Bool) (r : Regs) : Sees r (Register.InGuardedPage.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s12 (v : Bool) (r : Regs) : Sees r (Register.__InstructionStep.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s13 (v : Bool) (r : Regs) : Sees r (Register.__ExclusiveMonitorSet.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s14 (v : Bool) (r : Regs) : Sees r (Register.ShouldAdvanceIT.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s15 (v : Bool) (r : Regs) : Sees r (Register.ShouldAdvanceSS.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem s16 (v : BitVec 2) (r : Regs) : Sees r (Register.BTypeNext.set v r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem e4 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.__BranchTaken.set v r) = Register._EDSCR.get r := rfl
theorem e5 (v : BranchType) (r : Regs) : Register._EDSCR.get (Register.Branchtypetaken.set v r) = Register._EDSCR.get r := rfl
theorem e6 (v : BitVec 1) (r : Regs) : Register._EDSCR.get (Register.EventRegister.set v r) = Register._EDSCR.get r := rfl
theorem b6 (v : BitVec 1) (r : Regs) : (Register.EventRegister.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e7 (v : BitVec 32) (r : Regs) : Register._EDSCR.get (Register.__ThisInstr.set v r) = Register._EDSCR.get r := rfl
theorem b7 (v : BitVec 32) (r : Regs) : (Register.__ThisInstr.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e8 (v : __InstrEnc) (r : Regs) : Register._EDSCR.get (Register.__ThisInstrEnc.set v r) = Register._EDSCR.get r := rfl
theorem b8 (v : __InstrEnc) (r : Regs) : (Register.__ThisInstrEnc.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e9 (v : BitVec 4) (r : Regs) : Register._EDSCR.get (Register.__currentCond.set v r) = Register._EDSCR.get r := rfl
theorem b9 (v : BitVec 4) (r : Regs) : (Register.__currentCond.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e10 (v : Int) (r : Regs) : Register._EDSCR.get (Register.SEE.set v r) = Register._EDSCR.get r := rfl
theorem b10 (v : Int) (r : Regs) : (Register.SEE.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e11 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.InGuardedPage.set v r) = Register._EDSCR.get r := rfl
theorem b11 (v : Bool) (r : Regs) : (Register.InGuardedPage.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e12 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.__InstructionStep.set v r) = Register._EDSCR.get r := rfl
theorem b12 (v : Bool) (r : Regs) : (Register.__InstructionStep.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e13 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.__ExclusiveMonitorSet.set v r) = Register._EDSCR.get r := rfl
theorem b13 (v : Bool) (r : Regs) : (Register.__ExclusiveMonitorSet.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e14 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.ShouldAdvanceIT.set v r) = Register._EDSCR.get r := rfl
theorem b14 (v : Bool) (r : Regs) : (Register.ShouldAdvanceIT.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e15 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.ShouldAdvanceSS.set v r) = Register._EDSCR.get r := rfl
theorem b15 (v : Bool) (r : Regs) : (Register.ShouldAdvanceSS.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e16 (v : BitVec 2) (r : Regs) : Register._EDSCR.get (Register.BTypeNext.set v r) = Register._EDSCR.get r := rfl
theorem b16 (v : BitVec 2) (r : Regs) : (Register.BTypeNext.set v r).Branchtypetaken = r.Branchtypetaken := rfl

theorem written_sees (r : Regs) (elr spsr sp : BitVec 64) (ed : BitVec 32) :
    Sees r (written r elr spsr sp ed) := by
  unfold written
  refine Sees.trans ?_ (s16 _ _)
  refine Sees.trans ?_ (s15 _ _)
  refine Sees.trans ?_ (s14 _ _)
  refine Sees.trans ?_ (s13 _ _)
  refine Sees.trans ?_ (s12 _ _)
  refine Sees.trans ?_ (s11 _ _)
  refine Sees.trans ?_ (s10 _ _)
  refine Sees.trans ?_ (s9 _ _)
  refine Sees.trans ?_ (s8 _ _)
  refine Sees.trans ?_ (s7 _ _)
  refine Sees.trans ?_ (s6 _ _)
  refine Sees.trans ?_ (s5 _ _)
  refine Sees.trans ?_ (s4 _ _)
  refine Sees.trans ?_ (s3 _ _)
  refine Sees.trans ?_ (s2 _ _)
  refine Sees.trans ?_ (s1 _ _)
  exact s0 _ _

theorem edscr_set (ed : BitVec 32) (q : Regs) :
    Register._EDSCR.get (Register._EDSCR.set ed q) = ed := by
  change (q.bank_BitVec_32.set ._EDSCR ed) ._EDSCR = ed
  exact setSame q.bank_BitVec_32 ._EDSCR ed

theorem written_ed (r : Regs) (elr spsr sp : BitVec 64) (ed : BitVec 32) :
    Register._EDSCR.get (written r elr spsr sp ed) = ed := by
  unfold written
  rw [e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4]
  exact edscr_set ed _

theorem written_taken (r : Regs) (elr spsr sp : BitVec 64) (ed : BitVec 32) :
    (written r elr spsr sp ed).Branchtypetaken = .BranchType_ERET := by
  unfold written
  rw [b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6]
  rfl

theorem written_next (r : Regs) (elr spsr sp : BitVec 64) (ed : BitVec 32) :
    Register.BTypeNext.get (written r elr spsr sp ed) = 0#2 := by
  unfold written
  rfl

theorem user_same {s t : State} (el : s.regs.PSTATE.EL = 0#2) (h : Sees s.regs t.regs) :
    OSWitness.Machine.userRegs t = OSWitness.Machine.userRegs s := by
  obtain ⟨a, b, c, d, e, f, g, i, j, _⟩ := h
  simp only [OSWitness.Machine.userRegs, IsaWitness.Std.UserView.projRegs, a, b, c, d, e, f, g, i, j,
    el, beq_self_eq_true, ite_true]

/-- The registers `b` the return was evaluated from may differ from those of `s` in registers that
nobody reads, for example the instruction word of the last cycle. -/
structure Base (s : State) (b : Regs) : Prop where
  agree : Agree kept s.regs b
  user : OSWitness.Machine.userRegs { s with regs := b } = OSWitness.Machine.userRegs s
  pipe : debugPipe b = debugPipe s.regs
  el : b.PSTATE.EL = 0#2
  spe : EL0.SpeOff { s with regs := b }

theorem Returned.ofList {s t : State} {b : Regs} {elr spsr sp : BitVec 64}
    (mem : t.mem = s.mem) (tags : t.tags = s.tags) (base : Base s b)
    (regs : t.regs = written b elr spsr sp (debugPipe b)) : Returned s t ∧ Sees b t.regs := by
  have ed : Register._EDSCR.get t.regs = debugPipe b := by rw [regs]; exact written_ed _ _ _ _ _
  have ab : Agree kept b t.regs := by rw [regs]; exact written_agree _ _ _ _ _
  have se : Sees b t.regs := by rw [regs]; exact written_sees _ _ _ _ _
  have ms : ∀ l ∈ [Loc.bBitVec_64 .MDCCSR_EL0], l ∈ kept := by decide +kernel
  have md : Register.MDCCSR_EL0.get t.regs = Register.MDCCSR_EL0.get b :=
    (agree_b64' (ls := [.bBitVec_64 .MDCCSR_EL0]) (fun l hl => ab l (ms l hl))
      .MDCCSR_EL0 (.head _)).symm
  refine ⟨⟨(user_same (s := { s with regs := b }) base.el se).trans base.user, mem, tags,
    agree_comp base.agree ab,
    (IsaWitness.ModelIface.Step.TwoRun.pipeStable ed md).trans base.pipe, ?_, ?_, ?_⟩, se⟩
  · unfold BttNotReset
    rw [regs, written_taken]
    exact fun h => by cases h
  · rw [regs]; exact written_next _ _ _ _ _
  · have x := base.spe
    unfold EL0.SpeOff EL0.speKey at x ⊢
    have w : t.regs.bank_BitVec_64 .PMBLIMITR_EL1 = b.bank_BitVec_64 .PMBLIMITR_EL1 :=
      se.wide _ (by decide) (by decide)
    change _get_PMBLIMITR_EL1_Type_E (t.regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1
    rw [w]; exact x

/-- `Resume` from the pieces of the cycle. -/
theorem resume_of_pieces {u v q f m x t : State} {drawn : __InstrEnc × BitVec 32} {pc : BitVec 64}
    (h1 : IsaWitness.Std.UserView.userPrefix u = .ok drawn v) (h2 : userFetchAddr v = .ok pc q)
    (h3 : __FetchInstr pc q = .ok (.__A64, IsaWitness.Std.Cycle.eretWord) f)
    (h4 : userMid .__A64 IsaWitness.Std.Cycle.eretWord f = .ok () m)
    (h5 : (__DecodeExecute (real := Rat) .__A64 IsaWitness.Std.Cycle.eretWord : SailM Unit) m = .ok () x)
    (h6 : Halted () m = .ok false m)
    (whole : (__InstructionExecute (real := Rat) () : SailM Unit) u = .ok () t)
    (el : t.regs.PSTATE.EL = 0#2) : Resume Rat u t := by
  delta Resume IsaWitness.Std.Cycle.eretPrefix IsaWitness.Std.Cycle.EretDecoded
  exact ⟨⟨drawn, v, pc, q, f, m, x, h1, h2, h3, h4, h5, fun h hh => by rw [h6] at hh; cases hh⟩, whole, el⟩

/-- Everything the round asks of the state after the return, from the register list alone. -/
theorem clauses {r : Launch} {P : VA → Prop} {entry s t : State} {k : LinuxK} {b : Regs}
    {elr spsr sp : BitVec 64} (el : s.regs.PSTATE.EL = 0#2) (mem : t.mem = s.mem)
    (tags : t.tags = s.tags) (base : Base s b)
    (regs : t.regs = written b elr spsr sp (debugPipe b))
    (c : entryConfig r P (MachineProfile entry) k s) :
    entryConfig r P (MachineProfile entry) k t ∧ userSide t = userSide s ∧
      pacKeysOf t = pacKeysOf { s with regs := b } ∧ t.regs.PSTATE = b.PSTATE ∧
      t.regs._PC = b._PC ∧ Agree rebuildLocs s.regs t.regs := by
  obtain ⟨h, se⟩ := Returned.ofList mem tags base regs
  refine ⟨h.config el c, h.side, ?_, se.ps, se.pc, h.rebuild⟩
  unfold pacKeysOf
  simp only [se.wide _ (show Bank_BitVec_64.APIAKeyHi_EL1 ≠ _ by decide) (by decide),
    se.wide _ (show Bank_BitVec_64.APIAKeyLo_EL1 ≠ _ by decide) (by decide),
    se.wide _ (show Bank_BitVec_64.APIBKeyHi_EL1 ≠ _ by decide) (by decide),
    se.wide _ (show Bank_BitVec_64.APIBKeyLo_EL1 ≠ _ by decide) (by decide),
    se.wide _ (show Bank_BitVec_64.APDAKeyHi_EL1 ≠ _ by decide) (by decide),
    se.wide _ (show Bank_BitVec_64.APDAKeyLo_EL1 ≠ _ by decide) (by decide),
    se.wide _ (show Bank_BitVec_64.APDBKeyHi_EL1 ≠ _ by decide) (by decide),
    se.wide _ (show Bank_BitVec_64.APDBKeyLo_EL1 ≠ _ by decide) (by decide),
    se.wide _ (show Bank_BitVec_64.APGAKeyHi_EL1 ≠ _ by decide) (by decide),
    se.wide _ (show Bank_BitVec_64.APGAKeyLo_EL1 ≠ _ by decide) (by decide)]
end CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
