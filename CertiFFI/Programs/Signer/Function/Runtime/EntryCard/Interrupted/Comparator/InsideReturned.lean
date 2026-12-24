/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Returned
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.InsideHandler

/-! The return to the comparator's second instruction, given the fetch of the return instruction. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideReturned
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideHandler (pc1)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned (Mm ofOk)
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open IsaWitness.Std (featureAt haltedAt)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted IsaWitness.Release.Export.KernelReturn CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.HandlerRun (userR landed handlerRegs)
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel
open IsaWitness.Std.UserView
open IsaWitness.Std.Cycle hiding eretWord
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std.MemModel IsaWitness.Std.Cycle IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime (SignerFootprint signerD)
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
/-- The kernel state at its return instruction. -/
def u (g : Vector (BitVec 64) 31) (sp : BitVec 64) (M : Mm) : State :=
  { initial .comparator M with regs := CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.HandlerRun.kernelRegs g sp pc1 }
variable (g : Vector (BitVec 64) 31) (sp : BitVec 64) (M : Mm)
/-- The state after the start of the cycle and the choice of the fetch address. -/
def q : State := { initial .comparator M with regs := (atFetch (u g sp ∅)).regs }
def beforeFetch : State := after (IsaWitness.Std.UserView.userPrefix (u g sp M))
theorem prefixOk : ran (IsaWitness.Std.UserView.userPrefix (u g sp M)) = true := by krfl
theorem fetchAt : userFetchAddr (beforeFetch g sp M) = .ok 0x510800#64 (q g sp M) := by krfl
/-- Registers after the fetch. -/
def F : Regs := Register.InGuardedPage.set false (q g sp ∅).regs
theorem fEl : (F g sp).PSTATE.EL = 2#2 := by krfl
theorem fRw : (F g sp).PSTATE.nRW = 0#1 := by krfl
theorem fBt : (F g sp).PSTATE.BTYPE = 0#2 := by krfl
theorem fA64 : featureAt (F g sp) .FEAT_AA64EL0 = true := by krfl
theorem fSee : Register.SEE.get (F g sp) = -1 := by krfl
theorem fEmu : Register.__emulator_termination_opcode.get (F g sp) = none := by krfl
theorem fCounters : countersOff (F g sp) = true := by krfl
theorem fAwake : haltedAt (beforeDecode (F g sp)) = false := by krfl
theorem fHandler : handlerRegs g sp pc1 false = beforeEret (F g sp) := by krfl
theorem speOk (s : State) : (match StatisticalProfilingEnabled () { s with regs := beforeDecode (F g sp) } with
    | .ok b _ => !b | _ => false) = true := by krfl
theorem speState (s : State) : after (StatisticalProfilingEnabled () { s with regs := beforeDecode (F g sp) }) =
    { s with regs := beforeDecode (F g sp), choiceOcc := (after (StatisticalProfilingEnabled ()
      { s with regs := beforeDecode (F g sp) })).choiceOcc } := by krfl
theorem user : (landed g sp pc1).PSTATE.EL = 0#2 := by krfl

/-- What is left: the fetch of the return instruction on the real tables, for memory `M`. -/
def FetchOk : Prop := ∃ f, __FetchInstr 0x510800#64 (q g sp M) = .ok (.__A64, IsaWitness.Std.Cycle.eretWord) f ∧
  f.regs = F g sp ∧ f.mem = M

theorem profiling : ProfilingOff (beforeDecode (F g sp)) := by
  intro s hs
  have es : s = { s with regs := beforeDecode (F g sp) } := by rw [← hs]
  have ok := speOk g sp s
  have st := speState g sp s
  rw [← es] at ok st
  cases r : StatisticalProfilingEnabled () s with
  | error e t => rw [r] at ok; cases ok
  | ok b t =>
    rw [r] at ok st
    have hb : b = false := by simpa using ok
    subst hb
    have st' : t = _ := st
    exact ⟨t, rfl, by rw [st']; exact hs.symm, by rw [st'], by rw [st'], by rw [st']⟩

theorem comes {g : Vector (BitVec 64) 31} {sp : BitVec 64} {M : Mm} (h : FetchOk g sp M) :
    ∃ t, Resume Rat (u g sp M) t ∧ t.regs = landed g sp pc1 ∧ t.mem = M := by
  obtain ⟨f, got, fr, fm⟩ := h
  obtain ⟨drawn, pre⟩ := ofOk _ (prefixOk g sp M)
  have ret : IsaWitness.Release.Export.KernelReturn.Returns f (landed g sp pc1) :=
    returns_of_checks fun m hm =>
    CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideHandler.checked g sp m false (by rw [fHandler, hm, fr])
  obtain ⟨t, res, tr, tm⟩ := assembled (real := Rat) pre (fetchAt g sp M) got
    (by rw [fr]; exact fEl g sp) (by rw [fr]; exact fRw g sp) (by rw [fr]; exact fBt g sp)
    (by rw [fr]; exact fA64 g sp) (by rw [fr, fSee]; decide) (by rw [fr]; exact fEmu g sp)
    (by rw [fr]; exact fCounters g sp) (by rw [fr]; exact profiling g sp)
    (by rw [fr]; exact fAwake g sp) ret (user g sp)
  exact ⟨t, res, tr, tm.trans fm⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideReturned
