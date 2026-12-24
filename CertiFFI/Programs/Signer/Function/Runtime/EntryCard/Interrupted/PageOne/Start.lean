/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Witness
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.PairText

/-! The start state of the example `mov x0, x1; ret`: the program counter is at the pair
and X1 is 42. The two instructions are the last ones of a C++ library function in the signer image
nothing is
claimed about that function. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
open CertiFFI.Programs.Signer.Runtime.EntryCard CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

def pcA : VA := pointer moveReturnOff
def movWord : BitVec 32 := 0xaa0103e0#32
def retWord : BitVec 32 := 0xd65f03c0#32

/-- X1 = 42 is what the function returns; X30 = `entry` is the return address outside the pair. -/
def pairX (i : Fin 31) : VA := match i.val with | 1 => 42 | _ => initialX i

/-- The signer witness machine, with only PC and the general registers replaced. -/
def s0 : State := edit state pcA (Vector.ofFn pairX)

theorem edit_pc (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
    (edit s pc g).regs._PC = pc := rfl
theorem edit_gpr (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
    (edit s pc g).regs.gpr = g := rfl
theorem s0_mem : s0.mem = state.mem := edit_mem _ _ _
theorem s0_pc : s0.regs._PC = pcA := edit_pc _ _ _
theorem s0_gpr : s0.regs.gpr = Vector.ofFn pairX := edit_gpr _ _ _
theorem s0_x30 : s0.regs.gpr[30] = entry := by
  have h : (Vector.ofFn pairX)[30] = pairX ⟨30, by decide⟩ := Vector.getElem_ofFn _
  simp only [s0_gpr]
  exact h
set_option maxRecDepth 40000 in
theorem return_outside : entry ≠ pcA ∧ entry ≠ pcA + 4 := by decide +kernel
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
