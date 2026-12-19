/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Image
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessMState

/-! A model input for the general loop entry. The caller's counter is replaced by
zero. The return instruction and the two persistent objects stay at image offsets.
The writable objects and the stack are on separate non-executable pages. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
open IsaWitness.Std IsaWitness.ModelIface.Model
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
set_option autoImplicit false

def pages : List Nat := [16, 17, x6Off / 4096, entryOff / 4096, returnOff / 4096]

def ram : List Nat :=
  List.range 16384 ++ pages.flatMap fun p => (List.range 4096).map (p * 4096 + ·)

/-- Identity mappings. Keep the four translation tables outside EL0. -/
def leaf (p : Nat) : BitVec 64 :=
  if p = 16 ∨ p = 17 then BitVec.ofNat 64 (4096*p + 0x40000000000743)
  else if p = x6Off / 4096 then BitVec.ofNat 64 (4096*p + 0x400000000007c3)
  else if p = entryOff / 4096 ∨ p = returnOff / 4096 then BitVec.ofNat 64 (4096*p + 0x7c3)
  else 0

def instrByte (w : BitVec 32) (i : Nat) : BitVec 8 :=
  w.extractLsb' (8 * (i % 4)) 8

def byte (a : Nat) : BitVec 8 :=
  if a < 12288 then CertiFFI.Card.Tests.State.W11.byte a
  else if a < 16384 then (leaf ((a - 12288) / 8)).extractLsb' (8 * (a % 8)) 8
  else if entryOff ≤ a ∧ a < entryOff + wordCount * 4 then
    instrByte (words ((a - entryOff) / 4)) (a - entryOff)
  else if returnOff ≤ a ∧ a < returnOff + 4 then instrByte resumeWord (a - returnOff)
  else if x5Off ≤ a ∧ a < x5Off + 40 then x5Data[a - x5Off]?.getD 0
  else if x6Off ≤ a ∧ a < x6Off + 40 then x6Data[a - x6Off]?.getD 0
  -- Synthetic allocator page at 0x10100, with three allocated cells.
  else if a = 0x10110 ∨ a = 0x10114 then 3
  else if a = 0x10000 ∨ a = 0x10080 then 2
  else if a = 0x10040 then 1
  else if a = 0x10004 ∨ a = 0x10044 ∨ a = 0x10084 then 40
  else 0

def regs : ArmFull.Regs :=
  let r := LtbSealWitnessM.stS.regs
  let g := ((r.gpr.set 0 0#64).set 1 0x10000#64).set 2 0x10040#64
  let g := (g.set 3 0x10080#64).set 4 0x10000#64
  let g := (g.set 5 (BitVec.ofNat 64 x5Off)).set 6 (BitVec.ofNat 64 x6Off)
  -- Retained caller credits for X4, X2 and X3 respectively.
  let g := ((g.set 19 0x10000#64).set 21 0x10040#64).set 22 0x10080#64
  { r with _PC := base 0, SP_EL0 := 0x12000#64, gpr := g.set 30 (BitVec.ofNat 64 returnOff) }

def initial : State :=
  { LtbSealWitnessM.stS with regs, mem := ram.foldl (fun m a => m.insert a (byte a)) ∅ }

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
