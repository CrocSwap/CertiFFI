module
public import {CARD}.Steps
public import IsaWitness.Release.Export.SvebUserFrame
/-! # {CARD}.FrameSteps

Frame at return, per word: each register-form word's cycle keeps the user registers (`UserKept`:
`SP_EL0`, EL, NZCV, the low 128 bits of each `Z`), from `SvebUserFrame.regForm_userR` with the
arguments of `Steps.stepN`. -/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace {CARD}

/-- A shifted-register logical write (shift 0) keeps the user registers. -/
theorem logical_hWu (op : LogicalOp) (iv : Bool)
    (o : IsaWitness.Forms.Impl.Forms.LogicalShift.Operands)
    (h1 : o.sf = 1#1) (h2 : o.shift = 0#2) (h3 : o.imm6 = 0#6) (r : Regs) :
    UserKept r (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op iv false o r) := by
  rw [V.logical_wr op iv o h1 h2 h3]; exact userKept_writeX64 _ _ _

/-- A shifted-register add/subtract write (no flags) keeps the user registers. -/
theorem addSub_hWu (op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)
    (h1 : x.sf = 1#1) (r : Regs) :
    UserKept r (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false op x r) := by
  rw [V.addSub_wr op x h1]; exact userKept_writeX64 _ _ _

open IsaWitness.Forms.Impl in
/-- The UBFM (LSR #63) write keeps the user registers. -/
theorem ubfm_hWu (wm tm : BitVec (Forms.LogicalImm.width U.ux)) (r : Regs) :
    UserKept r (Forms.Bitfield.writeResult false true U.ux wm tm r) := by
  unfold Forms.Bitfield.writeResult; exact userKept_writeX64 _ _ _

end {CARD}

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

namespace {CARD}.Steps
open IsaWitness.Release.Export.SvebM1b
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
  (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W →
    ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
  (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
  (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)

variable (w : BitVec 32)
  (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
  (hbti : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
    ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
  (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
    ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
    (cs.prog real dd.fields).run sExec = .ok () sMid →
    ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs)
include hCL hS4 hP hClean hDraws H hcyc hs0 hfw hbti hend

