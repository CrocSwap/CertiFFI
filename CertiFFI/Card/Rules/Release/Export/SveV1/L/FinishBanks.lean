/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Branch
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FoldControl
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Base
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.Release.Export.SveV1.V.Trap
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S4

public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.SimdLength Bytes Exception
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

theorem loadFinishBanks (a : Ld1bBi.Fields) {s u : State} {idx : Int}
    (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (hr : u.regs = Register.SEE.set idx s.regs) (hm : u.mem = s.mem) :
    let res := (Ld1bBi.finish a (lengthAt s.regs).toNat).run u
    (∃ t val, res = .ok () t ∧ t.regs = SimdReg.updateZ (Ld1bBi.zt a) val u.regs) ∨
    ∃ t, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.__BranchTaken = true ∧ t.regs.PSTATE.EL ≠ EL0 ∧
      t.regs.gpr = s.regs.gpr ∧ t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC ∧
      t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
  have seen := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready idx inv.1.1.1
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs hr seen
  obtain ⟨ru, mu, iu⟩ := sveWalkFrame ram mem inv hr hm live
  let vl := (lengthAt s.regs).toNat
  obtain ⟨v, seed, init, data, same, path⟩ := Ld1bBi.finishCut a vl u
  have vr : v.regs = u.regs := congrArg (·.regs) same
  rcases path with run | ⟨_, _, sp⟩
  · let n := Sail.Int.toNatChecked (Int.ediv vl 8)
    rcases loadFoldControl (pValue (Ld1bBi.pg a) n u.regs) (Ld1bBi.zt a) n
        (Ld1bBi.address a.imm4.toInt n (base a.rn u.regs)) data init
        (a.rn.toNat != 31) seed same ru iu mu with
      ⟨t, _, val, ok, _, _, effect, _⟩ | ⟨t, va, acc, bad, kind, trace, _⟩
    · exact .inl ⟨t, val, run.trans ok, effect⟩
    obtain ⟨_, _, _, _, ctx, quiet, take⟩ := loadAbortCut iu.1.1 kind trace
    have branch := IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet take
    have above : t.regs.PSTATE.EL ≠ EL0 := by
      rcases (abortEntry trace).1 with eq | eq <;> rw [eq] <;> decide
    obtain ⟨g, stack⟩ := trapBanks (.inr ⟨_, _, trace⟩)
    have saved := abortSaved trace
    rw [hr] at g stack saved
    exact .inr ⟨t, run.trans bad, branch, above, g, stack, saved⟩
  · have vp := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs vr live
    have mt : MatchesChipFull gb10 v.regs := by rw [vr, hr]; exact matched
    obtain ⟨t, bad, br, above⟩ := spFaultBranch vp (by rw [vr]; exact iu.1.1.2.1)
    obtain ⟨_, run, saved⟩ := spSaved v vp mt
    rw [bad] at run
    cases run
    rw [vr, hr] at saved
    exact .inr ⟨_, sp.trans bad, br, above, saved⟩

end CertiFFI.Card.Rules.Std.SveV1
