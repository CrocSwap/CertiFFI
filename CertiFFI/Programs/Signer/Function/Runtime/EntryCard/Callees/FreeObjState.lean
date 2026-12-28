/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf

/-! D2712. Register-only edit helpers (`_PC` and `gpr`) preserving memory and translation tables
across one memory-preserving hop. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.S3Rebuild S3RebuildCfg ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- A register file with its PC and general registers replaced. -/
@[expose] def editRegs (r : Regs) (pc : BitVec 64) (g : Vector (BitVec 64) 31) : Regs :=
  { r with _PC := pc, gpr := g }

/-- A state with its PC and general registers replaced. -/
@[expose] def edit (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) : State :=
  { s with regs := editRegs s.regs pc g }

theorem edit_mem (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
    (edit s pc g).mem = s.mem := rfl
theorem edit_tags (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
    (edit s pc g).tags = s.tags := rfl

/-- Replacing the PC and general registers changes no other location. -/
theorem copy_edit (l : Loc) (r : Regs) (pc : BitVec 64) (g : Vector (BitVec 64) 31)
    (h1 : ∀ i, l ≠ .gpr i) (h2 : l ≠ .field .«_PC») :
    l.copy r (editRegs r pc g) = editRegs r pc g := by
  cases l with
  | gpr i => exact absurd rfl (h1 i)
  | field f => cases f <;> first | rfl | exact absurd rfl h2
  | pstate f => cases f <;> rfl
  | vlow i =>
    have maskedSelf {n : Nat} (m z : BitVec n) : (z &&& ~~~m) ||| (z &&& m) = z := by
      ext j hj
      simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
      cases m[j] <;> simp
    simp only [Loc.copy, editRegs, maskedSelf]; simp
  | _ => simp [Loc.copy, editRegs, IsaWitness.Std.UserView.LocAlg.regmap_set_self]

theorem agree_edit {ls : List Loc} (r : Regs) (pc : BitVec 64) (g : Vector (BitVec 64) 31)
    (h1 : ∀ i, Loc.gpr i ∉ ls) (h2 : Loc.field .«_PC» ∉ ls) :
    Agree ls r (editRegs r pc g) :=
  fun l hl => copy_edit l r pc g (fun i e => h1 i (e ▸ hl)) (fun e => h2 (e ▸ hl))

theorem seeReset_edit (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
    seeReset (edit s pc g) = edit (seeReset s) pc g := rfl

theorem takenInv_edit (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
    TakenInv s (edit s pc g) :=
  ⟨rfl, fun _ hn => (hn rfl).elim,
    fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ ht => ht⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
