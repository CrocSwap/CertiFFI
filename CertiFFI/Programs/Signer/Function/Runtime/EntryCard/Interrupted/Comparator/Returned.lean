/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Landed
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.HandlerRun
public import CertiFFI.Card.Bridge.Release.Export.KernelReturn
public import CertiFFI.Card.Bridge.Std.MemModel.Variant

/-! The comparator's return, given the fetch of the return instruction. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned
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
abbrev Mm := Std.ExtHashMap Nat (BitVec 8)
/-- The kernel state at its return instruction. -/
def u (g : Vector (BitVec 64) 31) (sp : BitVec 64) (M : Mm) : State :=
  { initial .comparator M with regs := CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.HandlerRun.kernelRegs g sp compPC }
theorem ofOk {α : Type} (r : EStateM.Result (Sail.Error exception) State α) (h : ran r = true) :
    ∃ a, r = .ok a (after r) := by
  cases r with
  | ok a t => exact ⟨a, rfl⟩
  | error => cases h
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
theorem fHandler : handlerRegs g sp compPC false = beforeEret (F g sp) := by krfl
theorem speOk (s : State) : (match StatisticalProfilingEnabled () { s with regs := beforeDecode (F g sp) } with
    | .ok b _ => !b | _ => false) = true := by krfl
theorem speState (s : State) : after (StatisticalProfilingEnabled () { s with regs := beforeDecode (F g sp) }) =
    { s with regs := beforeDecode (F g sp), choiceOcc := (after (StatisticalProfilingEnabled ()
      { s with regs := beforeDecode (F g sp) })).choiceOcc } := by krfl
theorem user : (landed g sp compPC).PSTATE.EL = 0#2 := by krfl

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
    ∃ t, Resume Rat (u g sp M) t ∧ t.regs = landed g sp compPC ∧ t.mem = M := by
  obtain ⟨f, got, fr, fm⟩ := h
  obtain ⟨drawn, pre⟩ := ofOk _ (prefixOk g sp M)
  have ret : IsaWitness.Release.Export.KernelReturn.Returns f (landed g sp compPC) :=
    returns_of_checks fun m hm =>
    CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.HandlerRun.checked g sp m false (by rw [fHandler, hm, fr])
  obtain ⟨t, res, tr, tm⟩ := assembled (real := Rat) pre (fetchAt g sp M) got
    (by rw [fr]; exact fEl g sp) (by rw [fr]; exact fRw g sp) (by rw [fr]; exact fBt g sp)
    (by rw [fr]; exact fA64 g sp) (by rw [fr, fSee]; decide) (by rw [fr]; exact fEmu g sp)
    (by rw [fr]; exact fCounters g sp) (by rw [fr]; exact profiling g sp)
    (by rw [fr]; exact fAwake g sp) ret (user g sp)
  exact ⟨t, res, tr, tm.trans fm⟩

/-- General registers and stack pointer of the comparator at its entry. -/
def g0 : Vector (BitVec 64) 31 := (initial .comparator ∅).regs.gpr
def sp0 : BitVec 64 := (initial .comparator ∅).regs.SP_EL0
theorem start0 : userR g0 sp0 compPC = (initial .comparator ∅).regs := by krfl

theorem exists_landed (h : FetchOk g0 sp0 memC) : ∃ t, Landed t := by
  obtain ⟨t, res, regs, mem⟩ := comes h
  refine ⟨t, ⟨_, res⟩, mem, Subsingleton.elim _ _, compPC, 0x1000#64, (initial .comparator ∅).regs.SP_EL2, ?_⟩
  rw [regs, CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed.empty]
  unfold landed
  rw [start0]

/-- The features of the witness state. -/
def features : Feature → Bool := featureAt (initial .comparator ∅).regs

/-- The comparator interrupted any number of times on the measured chip, up to the fetch equation. -/
theorem closed (h : FetchOk g0 sp0 memC) : ∃ t, Landed t ∧ t ≠ sC := by
  obtain ⟨t, l⟩ := exists_landed h
  exact ⟨t, l, moved l⟩

/-- The comparator of the signer, interrupted `n` times for every `n`, on one machine. `t` is a state that
a real return from the kernel reaches. The statement does not say that the interrupt steps of the runs
end in `t`. The interrupts come at its entry, before the first instruction. The kernel
code is artificial: one return instruction, no handler. The start is one concrete state built for this
example. Both inputs are the number 0, read from memory, so the comparator answers 0. The deployment
is the signer's on the GB10, but with an empty program path, an empty buffer list and every run
admitted, so it is not the signer's real launch. -/
theorem comparatorInterruptedN (h : FetchOk g0 sp0 memC) : ∃ t, Landed t ∧
    t ≠ sC ∧ ∃ e : LArgs, e.pa = comparatorArg0 ∧ e.pb = comparatorArg1 ∧ e.ret = entry ∧
      XL record e kernel sC ∧ OnCore sC ∧ InitialAccess record kernel sC ∧
      e.a = CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Inputs.zeroWords ∧ e.b = CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Inputs.zeroWords ∧
      ∃ M : RealSys, Physical record (deployed features) M
        IsaWitness.Chip.GB10.MemModel.gb10MemConfig sC ∧ ∀ n,
        ∃ xs ks ls u, RealPath M kernel sC xs ks ls kernel u ∧ Fetches xs ls ∧
          arrivals xs (ls.map Prod.snd) = n ∧
          (∃ us : List V1ProcessFrame.Source, (∀ o ∈ us, o = .user) ∧
            Interrupts n [] us xs (ls.map Prod.snd)) ∧
          CardReturned e.ret u ∧
          (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧ Observed xs ls ∧
          resultFrame record kernel sC (SignerFootprint record) 0
            (fun v => v = (e.a.lessThanBit e.b).toBitVec) kernel u ∧
          noDelta xs (ls.map Prod.snd) := by
  obtain ⟨t, l⟩ := exists_landed h
  exact ⟨t, l, comparator features IsaWitness.Chip.GB10.MemModel.gb10MemConfig l⟩
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned
