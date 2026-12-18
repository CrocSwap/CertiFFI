/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import IsaWitness.ModelIface.Arch.Export.S4
/-!
# [X] `InScope` across the fetch's register update (CT0, D2427)

`inScope_fetchInstrRegs`: an `InScope` fact at `s` holds at `s` with the fetch's bookkeeping
register update (`fetchInstrRegs s.regs none`: step and branch-type-compatible flags cleared),
the form CT0's fetch transfer (`CT0SecKept`) uses. Public form of
`BookScope.inScope_Book` at that update.
-/
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.CT0FetchScope
set_option autoImplicit false

/-- A register-map update read back at a key (by `rfl`, as `TwoRunLdpScope.setRead`). -/
private theorem setRead {κ α : Type} [DecidableEq κ] (f : κ → α) (k : κ) (v : α) (k' : κ) :
    Sail.ConcurrencyInterfaceV1.RegMap.set f k v k' = if k' = k then v else f k' := rfl

private theorem book_fwd (s : State) :
    IsaWitness.Std.Kit.Closure.WKeep.W
      IsaWitness.Std.UserView.CycleExecuteFrames.bookkeepingReg (fetchInstrRegs s.regs none) s =
      { s with regs := fetchInstrRegs s.regs none } := by
  rcases s with ⟨r, m, t, e, o, x⟩
  simp only [IsaWitness.Std.Kit.Closure.WKeep.W,
    IsaWitness.Std.UserView.CycleExecuteFrames.bookkeepingReg, fetchInstrRegs]
  congr 1
  cases r
  simp [Register.__InstructionStep, Register.BTypeCompatible]
  repeat' apply And.intro
  all_goals (funext k; simp only [setRead]; repeat' split)
  all_goals simp_all

/-- **`InScope` across the fetch's register update.** -/
theorem inScope_fetchInstrRegs [IsaWitness.ModelIface.Step.StepFacts] {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg}
    (hs : InScope s va acc c) :
    InScope { s with regs := fetchInstrRegs s.regs none } va acc c := by
  have h := IsaWitness.Std.UserView.BookScope.inScope_Book (fetchInstrRegs s.regs none) hs
  rwa [book_fwd] at h

end CertiFFI.Card.Rules.Release.Export.CT0FetchScope
