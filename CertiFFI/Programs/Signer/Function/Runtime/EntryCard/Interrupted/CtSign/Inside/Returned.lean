/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.HandlerRun

/-! The signer's return, given the fetch of the return instruction. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.Returned
open IsaWitness.Std (featureAt haltedAt)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted IsaWitness.Release.Export.KernelReturn
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.HandlerRun (userR landed handlerRegs Runs)
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.UserView
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
abbrev Mm := Std.ExtHashMap Nat (BitVec 8)

/-- The kernel state at its return instruction. -/
def u (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) (M : Mm) : State :=
  { initial .ctKernel M with regs := HandlerRun.kernelRegs f g sp fs pc }
theorem ofOk {α : Type} (r : EStateM.Result (Sail.Error exception) State α) (h : ran r = true) :
    ∃ a, r = .ok a (after r) := by
  cases r with
  | ok a t => exact ⟨a, rfl⟩
  | error => cases h
variable (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) (M : Mm)

/-- The state after the start of the cycle and the choice of the fetch address. -/
def q : State := { initial .ctKernel M with regs := (atFetch (u f g sp fs pc ∅)).regs }
def beforeFetch : State := after (IsaWitness.Std.UserView.userPrefix (u f g sp fs pc M))
theorem prefixOk : ran (IsaWitness.Std.UserView.userPrefix (u f g sp fs pc M)) = true := by krfl
theorem fetchAt : userFetchAddr (beforeFetch f g sp fs pc M) = .ok 0x510800#64 (q f g sp fs pc M) := by krfl

/-- Registers after the fetch. -/
def F : Regs := Register.InGuardedPage.set false (q f g sp fs pc ∅).regs
theorem fEl : (F f g sp fs pc).PSTATE.EL = 2#2 := by krfl
theorem fRw : (F f g sp fs pc).PSTATE.nRW = 0#1 := by krfl
theorem fBt : (F f g sp fs pc).PSTATE.BTYPE = 0#2 := by krfl
theorem fA64 : featureAt (F f g sp fs pc) .FEAT_AA64EL0 = true := by krfl
theorem fSee : Register.SEE.get (F f g sp fs pc) = -1 := by krfl
theorem fEmu : Register.__emulator_termination_opcode.get (F f g sp fs pc) = none := by krfl
theorem fCounters : countersOff (F f g sp fs pc) = true := by krfl
theorem fAwake : haltedAt (beforeDecode (F f g sp fs pc)) = false := by krfl
theorem fHandler : handlerRegs f g sp fs pc false = beforeEret (F f g sp fs pc) := by krfl
theorem speOk (s : State) :
    (match StatisticalProfilingEnabled () { s with regs := beforeDecode (F f g sp fs pc) } with
    | .ok b _ => !b | _ => false) = true := by krfl
theorem speState (s : State) :
    after (StatisticalProfilingEnabled () { s with regs := beforeDecode (F f g sp fs pc) }) =
    { s with regs := beforeDecode (F f g sp fs pc), choiceOcc := (after (StatisticalProfilingEnabled ()
      { s with regs := beforeDecode (F f g sp fs pc) })).choiceOcc } := by krfl
theorem user : (landed f g sp fs pc).PSTATE.EL = 0#2 := by krfl

/-- What is left: the fetch of the return instruction on the real tables, for memory `M`. -/
def FetchOk : Prop :=
  ∃ w, __FetchInstr 0x510800#64 (q f g sp fs pc M) = .ok (.__A64, IsaWitness.Std.Cycle.eretWord) w ∧
  w.regs = F f g sp fs pc ∧ w.mem = M

theorem profiling : ProfilingOff (beforeDecode (F f g sp fs pc)) := by
  intro s hs
  have es : s = { s with regs := beforeDecode (F f g sp fs pc) } := by rw [← hs]
  have ok := speOk f g sp fs pc s
  have st := speState f g sp fs pc s
  rw [← es] at ok st
  cases r : StatisticalProfilingEnabled () s with
  | error e t => rw [r] at ok; cases ok
  | ok b t =>
    rw [r] at ok st
    have hb : b = false := by simpa using ok
    subst hb
    have st' : t = _ := st
    exact ⟨t, rfl, by rw [st']; exact hs.symm, by rw [st'], by rw [st'], by rw [st']⟩

theorem comes {f : BitVec 4} {g : Vector (BitVec 64) 31} {sp fs pc : BitVec 64} {M : Mm}
    (runs : Runs f pc) (h : FetchOk f g sp fs pc M) :
    ∃ t, Resume Rat (u f g sp fs pc M) t ∧ t.regs = landed f g sp fs pc ∧ t.mem = M := by
  obtain ⟨w, got, fr, fm⟩ := h
  obtain ⟨drawn, pre⟩ := ofOk _ (prefixOk f g sp fs pc M)
  have ret : IsaWitness.Release.Export.KernelReturn.Returns w (landed f g sp fs pc) :=
    returns_of_checks fun m hm =>
    runs.checked g sp fs m false (by rw [fHandler, hm, fr])
  obtain ⟨t, res, tr, tm⟩ := assembled (real := Rat) pre (fetchAt f g sp fs pc M) got
    (by rw [fr]; exact fEl f g sp fs pc) (by rw [fr]; exact fRw f g sp fs pc) (by rw [fr]; exact fBt f g sp fs pc)
    (by rw [fr]; exact fA64 f g sp fs pc) (by rw [fr, fSee]; decide) (by rw [fr]; exact fEmu f g sp fs pc)
    (by rw [fr]; exact fCounters f g sp fs pc) (by rw [fr]; exact profiling f g sp fs pc)
    (by rw [fr]; exact fAwake f g sp fs pc) ret (user f g sp fs pc)
  exact ⟨t, res, tr, tm.trans fm⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.Returned
