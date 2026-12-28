/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Plan
public import CertiFFI.Grades.Interface.Relation
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView
/-! D2502. Each shim cycle is tied both to its image PC and to the
four bytes at the translated fetch address. -/
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Grades
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit.Shim
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

abbrev Image := List (BitVec 64 × BitVec 32)

structure AtWord (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (img : Image) (w : BitVec 32) (s t : State) : Prop where
  lookup : lookupImgWord img s.regs._PC = some w
  fetch : UserView.fetchWord? (seeReset s) s.regs._PC = some w
  run : UserCycle real inv s t

inductive Path (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (img : Image) : List (BitVec 32) → State → State → Prop where
  | nil (s) : Path real inv img [] s s
  | cons {w ws s u t} : AtWord real inv img w s u →
      (ws ≠ [] → u.regs._PC = s.regs._PC + 4#64) →
      Path real inv img ws u t → Path real inv img (w :: ws) s t

/-- Concrete execution cuts. The direct BL enters the callee. Its RET
comes back to the post-index load at base+20. -/
structure ShimCard (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (img : Image) (p : Plan) (n : Nat) (s a b t : State) : Prop where
  align : s.regs.SP_EL0.toNat % 16 = 0
  room : 16 * (p.scratch.val + 1) ≤ s.regs.SP_EL0.toNat
  prologue : Path real inv img p.pre s a
  direct : a.regs._PC = p.target s.regs._PC
  link : a.regs.gpr[30] = s.regs._PC + 20#64
  body : RunG (UserCycle real inv) n a b
  resume : b.regs._PC = a.regs.gpr[30]
  epilogue : Path real inv img p.post b t

end CertiFFI.Card.Rules.Release.TwoRun.Dit.Shim
