/- SPDX-License-Identifier: Apache-2.0 -/
/-
This regression file has no module header, and nothing imports it. It is the only file that imports
two program folders: `CertiFFI/Programs/PageOne`, whose example `plain` is `mov x0, x1; ret`,
and `CertiFFI/Programs/Signer`.
The example here runs on the signer's kernel record, machine and memory image, not on ones of its own.
Those two instructions are the end of a C++ library function inside the signer image. The file states
nothing about that function, and the signer has no function called `plain`.

What it checks: the certificate of the example, generated once more for that address, has premises that
hold in one state of the signer machine, and real executions exist from there with every number of
interrupts, all of which end as the certificate says. In these executions only the first interrupt
changes the machine state. That is a property of the constructed runs, not part of the statement below.
-/
import CertiFFI.Programs.PageOne.Function.Gen.Interrupted
import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Example.Gen.Interrupted
import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Theorem

noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Certificate
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness (entry)
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join (kernel record)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Card.Walk CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open IsaWitness.Std (State)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware
open CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Example (image Demo.plain.interrupted)
open CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Example.Demo.plain
  (Loaded Done site listing accessPlan loaded)
set_option autoImplicit false
set_option maxRecDepth 20000

theorem site0 : site image 0 = pcA := by decide +kernel
theorem site1 : site image 1 = pcA + 4#64 := by decide +kernel

theorem certLoaded : Loaded image accessPlan Pair.env := by
  apply loaded
  intro i hi
  match i, hi with
  | 0, _ => exact .inl ⟨site0, by decide +kernel⟩
  | 1, _ => exact .inr ⟨site1, by decide +kernel⟩
  | _ + 2, h => exact absurd h (by simp [listing])

/-- The instructions of page one, of the example at this address, and of the signer image agree. -/
example :
    (∀ i < 2, CertiFFI.Programs.PageOne.Function.Demo.plain.listing.words i = listing.words i ∧
      Pair.listing.words i = listing.words i) ∧
    CertiFFI.Programs.PageOne.Function.Demo.plain.listing.count = listing.count ∧
    Pair.listing.count = listing.count := by decide +kernel

/-- Page one and the example at this address have the same model. -/
example : CertiFFI.Programs.PageOne.Function.plain =
    CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Example.plain := rfl

/-- Every premise of the certificate holds in the state `sB`, where X1 is 42. -/
def Entered : Prop :=
  Loaded image accessPlan Pair.env ∧ Pair.env.Safe ∧ OpStep.CodeDet Pair.env.code ∧
  Region.At Pair.env (site image 0) sB ∧ Pair.env.ret.toNat < 2^55 ∧
  sB.regs.gpr[30] = Pair.env.ret ∧
  (∀ p w, Pair.env.code p w → ∀ i < 4, P (p + BitVec.ofNat 64 i)) ∧
  CertiFFI.Card.Entry.Interrupted.Entry P kernel sB ∧ sB.regs._PC = pcA ∧ sB.regs.gpr[1] = 42#64

theorem entered : Entered := by
  obtain ⟨enter, pc, x1, _⟩ := PageOne.interrupted
  exact ⟨certLoaded, Pair.safe, Pair.det, by rw [site0]; exact Pair.atStart, Pair.retLow, Pair.link,
    Pair.declared, enter, pc, x1⟩

theorem evidence : Entered ∧ ∃ M : RealSys,
    CertiFFI.Card.Entry.Interrupted.Physical record P D₀ M IsaWitness.Chip.GB10.MemModel.gb10MemConfig sB ∧
    ∃ (steps : Nat) (cert : State), Region.Run Pair.env steps sB cert ∧ cert.regs._PC = Pair.env.ret ∧
      Done sB sB.regs.gpr[1] cert ∧
      ∀ n, ∃ xs ks ls u, RealPath M kernel sB xs ks ls kernel u ∧ Fetches xs ls ∧
        arrivals xs (ls.map Prod.snd) = n ∧ Interrupts n [.user] [.user] xs (ls.map Prod.snd) ∧
        CardReturned entry u ∧ (∀ st ∈ xs, ¬ CardReturned entry st.pre) ∧
        u.regs.gpr[0] = sB.regs.gpr[1] ∧
        CertiFFI.Card.Interrupt.Entry.Same P kernel cert kernel u ∧
        attempts (fun _ _ => False) xs (ls.map Prod.snd) := by
  obtain ⟨_, _, _, _, _, _, _, _, M, phys, _, _, _, _, runs⟩ := PageOne.interrupted
  obtain ⟨load, good, det, start, low, link, code, enter, _⟩ := entered
  obtain ⟨steps, cert, ran, ret, done, all⟩ :=
    Demo.plain.interrupted.2 record P kernel Pair.env sB load good det start low link code enter
  refine ⟨entered, M, phys, steps, cert, ran, ret, done, fun n => ?_⟩
  obtain ⟨xs, ks, ls, u, path, fetch, count, turns, back, first, value, _, wrote, _⟩ := runs n
  exact ⟨xs, ks, ls, u, path, fetch, count, turns, back, first, value,
    (all D₀ M _ phys xs ks ls kernel u path fetch back first).1, wrote⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Certificate

/--
info: 'CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Certificate.evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Certificate.evidence
