/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Returned
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.ReturnFetch

/-! The signer's comparator, interrupted any number of times. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Theorem
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted IsaWitness.Release.Export.KernelReturn CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.Cycle IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime (SignerFootprint signerD)
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
theorem fetchOk : FetchOk g0 sp0 memC := CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.ReturnFetch.fetchOk

/-- The comparator of the signer, interrupted `n` times for every `n`, on one machine. `t` is a state that
a real return from the kernel reaches. The statement does not say that the interrupt steps of the runs
end in `t`. The interrupts come at its entry, before the first instruction. The kernel
code is artificial: one return instruction, no handler. The start is one concrete state built for this
example. Both inputs are the number 0, read from memory, so the comparator answers 0. The deployment
is the signer's on the GB10, but with an empty program path, an empty buffer list and every run
admitted, so it is not the signer's real launch. -/
theorem comparatorInterruptedN : ∃ t, Landed t ∧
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
          noDelta xs (ls.map Prod.snd) :=
  CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned.comparatorInterruptedN fetchOk
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Theorem
