/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealPosTrace

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.Example
open SealPosWitness
open OSWitness.Deploy.MemLink OSWitness.Machine
set_option autoImplicit false

/-- Synthetic indexing inputs only. No hardware or Linux correspondence is asserted. -/
def step (pc : VA) : RunStep :=
  ⟨0, false, .cycle, (obsAt pc).start, (obsAt pc).post⟩

def gap : RunStep :=
  ⟨0, true, .atomic (fun _ => False) (fun _ => False) (fun _ => False) none,
    stPC 4, stPC 4⟩

def mixed : List RunStep := [step 0, gap, step 4]

def twice : CycleProj where
  obs x n := if n = 2 then some (obsAt 4) else P2.obs x n

def repeated : List RunStep := mixed ++ [step 4]

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.Example
end
